#!/usr/bin/env python3
"""
Exact Pareto / Enumeration BFS & Dijkstra for K_{m,m} black pebbling
(with and without slideOutput), across 4 completion conventions:
  1. Visit-All:          visited_out_count == m
  2. Visit-All-Clean:    visited_out_count == m and in_count == 0 and out_count == 0
  3. Coexist-All:        out_count == m
  4. Coexist-All-Clean:  out_count == m and in_count == 0

Pure Python 3.9 (uses bin(x).count('1'), no numpy, no int.bit_count()).
"""

import heapq
from collections import deque


def popcount(x):
    return bin(x).count('1')


CONVENTIONS = [
    "Visit-All",
    "Visit-All-Clean",
    "Coexist-All",
    "Coexist-All-Clean",
]


def is_goal_sym(conv, m, a, b, v):
    if conv == "Visit-All":
        return v == m
    elif conv == "Visit-All-Clean":
        return v == m and a == 0 and b == 0
    elif conv == "Coexist-All":
        return b == m
    elif conv == "Coexist-All-Clean":
        return b == m and a == 0
    raise ValueError(conv)


def is_goal_full(conv, m, in_mask, out_mask, vis_mask):
    full_mask = (1 << m) - 1
    if conv == "Visit-All":
        return vis_mask == full_mask
    elif conv == "Visit-All-Clean":
        return vis_mask == full_mask and in_mask == 0 and out_mask == 0
    elif conv == "Coexist-All":
        return out_mask == full_mask
    elif conv == "Coexist-All-Clean":
        return out_mask == full_mask and in_mask == 0
    raise ValueError(conv)


def neighbors_sym(m, S, a, b, v, allow_slide=True):
    """
    Yield (next_state, move_type, in_place_inc) from symmetry-reduced state (a, b, v).
    move_type in {'placeInput', 'placeOutput', 'slideOutput', 'remove'}.
    in_place_inc = 1 iff inputCount strictly increases (matches inputPlacements in Lean).
    """
    card = a + b
    # 1. placeInput (strictly increasing)
    if a < m and card < S:
        yield (a + 1, b, v), "placeInput", 1

    # 2. placeOutput (requires all m inputs pebbled and card < S)
    if a == m and card < S:
        # onto unvisited output
        if v < m:
            yield (a, b + 1, v + 1), "placeOutput", 0
        # onto previously visited but currently unpebbled output
        if b < v:
            yield (a, b + 1, v), "placeOutput", 0

    # 3. slideOutput (requires all m inputs pebbled, card <= S, and m >= 1)
    if allow_slide and a == m and m >= 1 and card <= S:
        # onto unvisited output
        if v < m:
            yield (a - 1, b + 1, v + 1), "slideOutput", 0
        # onto previously visited, currently unpebbled output
        if b < v:
            yield (a - 1, b + 1, v), "slideOutput", 0
        # onto already pebbled output (reduces a by 1, keeps b, v)
        if b > 0:
            yield (a - 1, b, v), "slideOutput", 0

    # 4. remove
    if card <= S:
        if a > 0:
            yield (a - 1, b, v), "remove", 0
        if b > 0:
            yield (a, b - 1, v), "remove", 0


def neighbors_full(m, S, in_mask, out_mask, vis_mask, allow_slide=True):
    """
    Yield (next_state, move_type, in_place_inc) from full bitmask state.
    Strictly mirrors KmmStep in SeparatorRecomputation.lean (omitting idle).
    """
    full_mask = (1 << m) - 1
    in_cnt = popcount(in_mask)
    out_cnt = popcount(out_mask)
    card = in_cnt + out_cnt

    # 1. placeInput i
    if card < S:
        for i in range(m):
            bit = 1 << i
            n_in = in_mask | bit
            inc = 1 if (in_mask & bit) == 0 else 0
            if n_in != in_mask:
                yield (n_in, out_mask, vis_mask), "placeInput", inc

    # 2. placeOutput j
    if in_mask == full_mask and card < S:
        for j in range(m):
            bit = 1 << j
            n_out = out_mask | bit
            n_vis = vis_mask | bit
            if n_out != out_mask or n_vis != vis_mask:
                yield (in_mask, n_out, n_vis), "placeOutput", 0

    # 3. slideOutput i j
    if allow_slide and in_mask == full_mask and card <= S:
        for i in range(m):
            n_in = in_mask & ~(1 << i)
            for j in range(m):
                bit = 1 << j
                n_out = out_mask | bit
                n_vis = vis_mask | bit
                yield (n_in, n_out, n_vis), "slideOutput", 0

    # 4. remove v
    if card <= S:
        for i in range(m):
            bit = 1 << i
            if in_mask & bit:
                yield (in_mask & ~bit, out_mask, vis_mask), "remove", 0
        for j in range(m):
            bit = 1 << j
            if out_mask & bit:
                yield (in_mask, out_mask & ~bit, vis_mask), "remove", 0


def solve_dijkstra(m, S, conv, mode="sym", objective="time_first", allow_slide=True):
    """
    objective:
      - 'time_first': minimize (steps, in_placements)
      - 'recomp_first': minimize (in_placements, steps)
    Returns (steps, in_placements, breakdown_dict) or None if unreachable.
    breakdown_dict has keys: 'placeInput', 'placeOutput', 'slideOutput', 'remove'.
    """
    start = (0, 0, 0)
    if S < 0:
        return None
    # Check if start is already goal (e.g. m == 0)
    goal_fn = is_goal_sym if mode == "sym" else is_goal_full
    nbr_fn = neighbors_sym if mode == "sym" else neighbors_full

    if goal_fn(conv, m, *start):
        return (0, 0, {"placeInput": 0, "placeOutput": 0, "slideOutput": 0, "remove": 0})

    # Priority queue entries: (primary, secondary, state)
    pq = [(0, 0, start)]
    best = {start: (0, 0)}
    parent = {}  # state -> (prev_state, move_type)

    while pq:
        c1, c2, st = heapq.heappop(pq)
        if (c1, c2) != best.get(st):
            continue
        if goal_fn(conv, m, *st):
            # reconstruct breakdown
            bd = {"placeInput": 0, "placeOutput": 0, "slideOutput": 0, "remove": 0}
            cur = st
            while cur in parent:
                prev, mv = parent[cur]
                bd[mv] += 1
                cur = prev
            if objective == "time_first":
                return (c1, c2, bd)
            else:
                return (c2, c1, bd)

        for nst, mv, inc in nbr_fn(m, S, *st, allow_slide=allow_slide):
            if objective == "time_first":
                nc1, nc2 = c1 + 1, c2 + inc
            else:
                nc1, nc2 = c1 + inc, c2 + 1
            prev_best = best.get(nst)
            if prev_best is None or (nc1, nc2) < prev_best:
                best[nst] = (nc1, nc2)
                parent[nst] = (st, mv)
                heapq.heappush(pq, (nc1, nc2, nst))
    return None


def cross_check_sym_vs_full(max_m=3, allow_slide=True):
    mismatches = 0
    checks = 0
    for m in range(0, max_m + 1):
        for S in range(0, 2 * m + 2):
            for conv in CONVENTIONS:
                for obj in ("time_first", "recomp_first"):
                    r_sym = solve_dijkstra(m, S, conv, mode="sym", objective=obj, allow_slide=allow_slide)
                    r_full = solve_dijkstra(m, S, conv, mode="full", objective=obj, allow_slide=allow_slide)
                    checks += 1
                    v_sym = None if r_sym is None else (r_sym[0], r_sym[1])
                    v_full = None if r_full is None else (r_full[0], r_full[1])
                    if v_sym != v_full:
                        print(f"MISMATCH! slide={allow_slide} m={m} S={S} {conv} {obj}: sym={v_sym} full={v_full}")
                        mismatches += 1
    return checks, mismatches


def print_tables(max_m=5, allow_slide=True):
    label = "WITH SLIDES (KmmStep)" if allow_slide else "WITHOUT SLIDES (Standard Black Pebbling)"
    print("=" * 100)
    print(f"RESULTS: {label}")
    print("=" * 100)
    for conv in CONVENTIONS:
        print(f"\n--- Convention: {conv} ---")
        header = (
            f"{'m':>2} {'S':>2} | {'T_min':>5} {'I(T_min)':>8} | "
            f"{'I_min':>5} {'T(I_min)':>8} | {'Tradeoff?':>9} | {'rho_m(S)':>8} | "
            f"{'(in,pOut,sOut,rem) @ T_min':>26}"
        )
        print(header)
        print("-" * len(header))
        for m in range(1, max_m + 1):
            for S in range(m, 2 * m + 1):
                rt = solve_dijkstra(m, S, conv, mode="sym", objective="time_first", allow_slide=allow_slide)
                ri = solve_dijkstra(m, S, conv, mode="sym", objective="recomp_first", allow_slide=allow_slide)
                if rt is None:
                    print(f"{m:>2} {S:>2} | {'INF':>5} {'INF':>8} | {'INF':>5} {'INF':>8} | {'N/A':>9} | {'N/A':>8} | {'INFEASIBLE':>26}")
                    continue
                t_min, i_at_tmin, bd = rt
                t_at_imin, i_min, _ = ri
                tradeoff = "YES" if (t_min != t_at_imin or i_at_tmin != i_min) else "no"
                rho = (i_min - m) / float(m)
                bd_str = f"({bd['placeInput']},{bd['placeOutput']},{bd['slideOutput']},{bd['remove']})"
                print(
                    f"{m:>2} {S:>2} | {t_min:>5} {i_at_tmin:>8} | "
                    f"{i_min:>5} {t_at_imin:>8} | {tradeoff:>9} | {rho:>8.4f} | {bd_str:>26}"
                )


def check_edge_cases():
    print("\n" + "=" * 100)
    print("EDGE CASES: m = 0 and S < m")
    print("=" * 100)
    for allow_slide in (True, False):
        print(f"\nallow_slide={allow_slide}:")
        for conv in CONVENTIONS:
            r0 = solve_dijkstra(0, 0, conv, mode="sym", objective="time_first", allow_slide=allow_slide)
            print(f"  m=0, S=0, {conv}: {r0}")
        # Check S < m for m=1..4
        any_feasible = False
        for m in range(1, 5):
            for S in range(0, m):
                for conv in CONVENTIONS:
                    r = solve_dijkstra(m, S, conv, mode="sym", objective="time_first", allow_slide=allow_slide)
                    if r is not None:
                        any_feasible = True
                        print(f"  UNEXPECTED FEASIBLE: m={m}, S={S}, {conv}: {r}")
        if not any_feasible:
            print("  All S < m (for m=1..4, all 4 conventions): INFEASIBLE (None).")


def closed_form(m, S, conv, allow_slide=True):
    """
    Inferred closed-form (T_min, I_min) or None if infeasible.
    """
    if m == 0:
        return (0, 0) if S >= 0 else None
    if allow_slide:
        if conv == "Visit-All":
            if S < m:
                return None
            elif S == m:
                return (4 * m - 2, 2 * m - 1)
            else:
                return (max(2 * m, 4 * m - 1 - S), m)
        elif conv == "Visit-All-Clean":
            if S < m:
                return None
            elif S == m:
                return (5 * m - 2, 2 * m - 1)
            else:
                return (4 * m - 1, m)
        elif conv == "Coexist-All":
            if S < 2 * m - 1:
                return None
            else:
                return (2 * m, m)
        elif conv == "Coexist-All-Clean":
            if S < 2 * m - 1:
                return None
            else:
                return (3 * m - 1, m)
    else:
        if conv == "Visit-All":
            if S <= m:
                return None
            else:
                return (max(2 * m, 4 * m - S), m)
        elif conv == "Visit-All-Clean":
            if S <= m:
                return None
            else:
                return (4 * m, m)
        elif conv == "Coexist-All":
            if S < 2 * m:
                return None
            else:
                return (2 * m, m)
        elif conv == "Coexist-All-Clean":
            if S < 2 * m:
                return None
            else:
                return (3 * m, m)
    raise ValueError(conv)


def verify_closed_forms(max_m=10):
    total = 0
    mismatches = 0
    tradeoffs = 0
    for allow_slide in (True, False):
        for m in range(0, max_m + 1):
            for S in range(0, 2 * m + 2):
                for conv in CONVENTIONS:
                    rt = solve_dijkstra(m, S, conv, mode="sym", objective="time_first", allow_slide=allow_slide)
                    ri = solve_dijkstra(m, S, conv, mode="sym", objective="recomp_first", allow_slide=allow_slide)
                    cf = closed_form(m, S, conv, allow_slide=allow_slide)
                    total += 1
                    vt = None if rt is None else (rt[0], rt[1])
                    vi = None if ri is None else (ri[0], ri[1])
                    if vt != vi:
                        tradeoffs += 1
                        print(f"TRADEOFF: slide={allow_slide} m={m} S={S} {conv}: time_first={vt} recomp_first={vi}")
                    if vt != cf:
                        mismatches += 1
                        print(f"CF MISMATCH: slide={allow_slide} m={m} S={S} {conv}: exact={vt} cf={cf}")
    return total, mismatches, tradeoffs


def check_max_I_among_Tmin(max_m=5):
    """
    Check if any time-optimal trace can have strictly larger inputPlacements than I_min.
    Uses BFS by step layer tracking max inputPlacements per state at each step.
    """
    diffs = []
    for allow_slide in (True, False):
        for m in range(1, max_m + 1):
            for S in range(m, 2 * m + 1):
                for conv in CONVENTIONS:
                    rt = solve_dijkstra(m, S, conv, mode="sym", objective="time_first", allow_slide=allow_slide)
                    if rt is None:
                        continue
                    t_min, i_min, _ = rt
                    # DP over t = 0..t_min: state -> max_I
                    layer = {(0, 0, 0): 0}
                    for _ in range(t_min):
                        nlayer = {}
                        for st, cur_i in layer.items():
                            for nst, _, inc in neighbors_sym(m, S, *st, allow_slide=allow_slide):
                                ni = cur_i + inc
                                if ni > nlayer.get(nst, -1):
                                    nlayer[nst] = ni
                        layer = nlayer
                    max_i_goal = max(
                        cur_i for st, cur_i in layer.items() if is_goal_sym(conv, m, *st)
                    )
                    if max_i_goal != i_min:
                        diffs.append((allow_slide, m, S, conv, t_min, i_min, max_i_goal))
    return diffs


if __name__ == "__main__":
    for slide in (True, False):
        checks, mismatches = cross_check_sym_vs_full(max_m=3, allow_slide=slide)
        print(f"Cross-check (sym vs full, m=0..3, S=0..2m+1, slide={slide}): {checks} checks, {mismatches} mismatches.")
        assert mismatches == 0

    total, cf_mis, tradeoffs = verify_closed_forms(max_m=10)
    print(f"Closed-form verification (m=0..10, S=0..2m+1, both slide modes, all 4 convs): {total} checks, {cf_mis} mismatches, {tradeoffs} tradeoffs.")
    assert cf_mis == 0

    diffs = check_max_I_among_Tmin(max_m=5)
    print(f"Time-optimal traces with I > I_min (m=1..5, S=m..2m): {len(diffs)} cases.")
    for d in diffs:
        print("  ", d)

    check_edge_cases()
    print_tables(max_m=5, allow_slide=True)
    print_tables(max_m=5, allow_slide=False)
