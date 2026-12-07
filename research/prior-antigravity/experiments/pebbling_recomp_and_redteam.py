#!/usr/bin/env python3
"""Exact Track A / Track B / Track C comparison & Red-Team perturbation tests."""
from collections import deque
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from pebbling_labs import neighbors, solve_hitting_time, analyze_graph, make_paul_tarjan_chain


def make_multi_output_k_mm(m):
    """Multi-output complete bipartite K_{m, m}: m inputs (0..m-1), m outputs (m..2m-1).
    Each output depends on ALL m inputs; goal is to pebble ALL m outputs (not necessarily
    simultaneously, i.e., each output must be pebbled at least once — modeled by adding
    a bitmask of 'already_completed_outputs'!)."""
    pass


def analyze_multi_output_k_mm(m, max_S=6, allow_slide=False):
    """Exact BFS for pebbling ALL m outputs of K_{m,m} (each output v_j requires all m inputs
    pebbled simultaneously, without sliding so placing v_j needs m+1 pebbles OR with sliding
    needs m pebbles). State = (pebble_mask on 2m nodes, done_outputs_mask on m bits)."""
    n = 2 * m
    all_done = (1 << m) - 1
    print(f"\n=== MultiOutput K_{m},{m} (N={n}, slide={allow_slide}) ===")
    print(f"{'S':>2} | {'T_G(S)':>6} | {'Place':>5} | {'Recomp':>6} | {'|Q_reach|':>9}")
    print("-" * 46)
    for S in range(1, max_S + 1):
        start = (0, 0)
        dist = {start: 0}
        parent = {start: None}
        q = deque([start])
        best = None
        while q:
            mask, done = q.popleft()
            if done == all_done:
                best = (mask, done)
                break
            d = dist[(mask, done)]
            pop = bin(mask).count('1')
            # Remove
            mm = mask
            while mm:
                lsb = mm & -mm
                nxt = (mask ^ lsb, done)
                if nxt not in dist:
                    dist[nxt] = d + 1
                    parent[nxt] = (mask, done)
                    q.append(nxt)
                mm ^= lsb
            # Place input (0..m-1)
            if pop < S:
                for i in range(m):
                    bit = 1 << i
                    if not (mask & bit):
                        nxt = (mask | bit, done)
                        if nxt not in dist:
                            dist[nxt] = d + 1
                            parent[nxt] = (mask, done)
                            q.append(nxt)
            # Place output (m..2m-1) if all m inputs are pebbled
            inputs_mask = (1 << m) - 1
            if (mask & inputs_mask) == inputs_mask:
                for j in range(m):
                    bit = 1 << (m + j)
                    if not (mask & bit):
                        if pop < S:
                            nxt = (mask | bit, done | (1 << j))
                            if nxt not in dist:
                                dist[nxt] = d + 1
                                parent[nxt] = (mask, done)
                                q.append(nxt)
                        if allow_slide:
                            for i in range(m):
                                nxt = ((mask ^ (1 << i)) | bit, done | (1 << j))
                                if nxt not in dist:
                                    dist[nxt] = d + 1
                                    parent[nxt] = (mask, done)
                                    q.append(nxt)
        if best is None:
            print(f"{S:>2} | {'INF':>6} | {'-':>5} | {'-':>6} | {len(dist):>9}")
            continue
        T_opt = dist[best]
        path = []
        cur = best
        while cur is not None:
            path.append(cur)
            cur = parent[cur]
        path.reverse()
        placed = []
        for (a, _), (b, _) in zip(path, path[1:]):
            added = b & ~a
            if added:
                placed.append(added.bit_length() - 1)
        recomp = len(placed) - len(set(placed))
        print(f"{S:>2} | {T_opt:>6} | {len(placed):>5} | {recomp:>6} | {len(dist):>9}")


def analyze_stacked_pyramid_recomp(k, max_S=5):
    """True recomputation-forcing Stacked Pyramids (classic Paul-Tarjan / Lengauer-Tarjan):
    k copies of height-2 pyramid sharing the same 3 leaves, joined by a binary chain of apexes
    (so to pebble the top chain node, you must pebble each pyramid's apex while holding the
    running chain pebble -> forces recomputing the 3 shared leaves k-1 times at S=4!)."""
    # Leaves: 0, 1, 2
    preds = [[], [], []]
    apexes = []
    for c in range(k):
        m0 = len(preds); preds.append([0, 1])
        m1 = len(preds); preds.append([1, 2])
        ap = len(preds); preds.append([m0, m1])
        apexes.append(ap)
    # Chain apexes together: chain[0]=apexes[0], chain[c]=(chain[c-1], apexes[c])
    cur = apexes[0]
    for c in range(1, k):
        nxt = len(preds)
        preds.append([cur, apexes[c]])
        cur = nxt
    analyze_graph(len(preds), preds, cur, f"SharedBasePyrChain(h=2,k={k})", max_S=max_S, allow_slide=True)


def red_team_track_b_perturbations():
    """Test Track B (conductance & escape time) invariance on LT_Layered(w=3, k=1) at S=3."""
    n, preds, target, name = make_paul_tarjan_chain(1)
    S = 3
    target_bit = 1 << target
    dist = {0: 0}
    q = deque([0])
    while q:
        u = q.popleft()
        if u & target_bit:
            continue
        for w in neighbors(u, n, preds, S, True):
            if w not in dist:
                dist[w] = dist[u] + 1
                q.append(w)
    non_term = [u for u in dist if not (u & target_bit)]
    nt_idx = {u: i for i, u in enumerate(non_term)}
    m = len(non_term)
    adj = []
    for u in non_term:
        mapped = [-1 if (w & target_bit) else nt_idx[w] for w in neighbors(u, n, preds, S, True)]
        adj.append(mapped)

    base_h, _ = solve_hitting_time(non_term, nt_idx, adj)
    base_cross = sum(1 for row in adj for j in row if j == -1)
    base_tot = sum(len(row) for row in adj)
    base_phi = base_cross / base_tot

    # Perturbation 1: Add 1 rare shortcut edge directly from start state 0 to target (prob 0.01)
    h_short = [0.0] * m
    for _ in range(20000):
        diff = 0.0
        for i in range(m):
            nbs = adj[i]
            deg = len(nbs)
            s = sum(h_short[j] for j in nbs if j >= 0)
            if i == nt_idx[0]:
                # 0.01 prob jump to target (0), 0.99 normal walk
                nv = 1.0 + 0.99 * (s / deg)
            else:
                nv = 1.0 + s / deg
            diff = max(diff, abs(nv - h_short[i]))
            h_short[i] = nv
        if diff < 1e-7:
            break
    short_h = h_short[nt_idx[0]]

    # Perturbation 2: Duplicate 1 non-terminal state (idx 1) into D=10 identical copies (redirecting edges)
    # Adding 9 dummy copies of a non-terminal state with transitions back to original neighbors
    # inflates |Q| from 70 to 79 and changes Phi even though T_G(S) is UNCHANGED (= 10)!
    dup_adj = [list(row) for row in adj]
    for _ in range(9):
        dup_adj.append(list(adj[1]))
    # Also add edges from neighbors of 1 to the new copies
    for i in range(m):
        if 1 in adj[i]:
            dup_adj[i].extend(range(m, m + 9))
    dup_h, _ = solve_hitting_time(list(range(m + 9)), {i: i for i in range(m + 9)}, dup_adj)
    dup_cross = sum(1 for row in dup_adj for j in row if j == -1)
    dup_tot = sum(len(row) for row in dup_adj)
    dup_phi = dup_cross / dup_tot

    # Perturbation 3: Subdivide 1 edge from state 0 to a non-optimal neighbor into length 10
    sub_adj = [list(row) for row in adj]
    target_nb = sub_adj[0][0]
    first_new = len(sub_adj)
    sub_adj[0][0] = first_new
    for step in range(9):
        sub_adj.append([first_new + step + 1] if step < 8 else [target_nb])
    sub_h, _ = solve_hitting_time(list(range(len(sub_adj))), {i: i for i in range(len(sub_adj))}, sub_adj)

    print("\n=== Red-Team Perturbations on Track B: LT_Layered(w=3, k=1), S=3 (T_G=10 unchanged!) ===")
    print(f"Baseline (non-lazy):           |Q_nt|={m:>3}, Phi={base_phi:.5f}, E[tau_B]={base_h:10.2f}")
    print(f"+1 rare shortcut (p=0.01):     |Q_nt|={m:>3}, Phi~{base_phi:.5f}, E[tau_B]={short_h:10.2f}  (COLLAPSES {base_h/short_h:.1f}x!)")
    print(f"State duplication (1->10):     |Q_nt|={m+9:>3}, Phi={dup_phi:.5f}, E[tau_B]={dup_h:10.2f}  (SHIFTS {dup_h/base_h:.2f}x!)")
    print(f"Path subdivision (1 edge->10): |Q_nt|={len(sub_adj):>3}, Phi~{base_phi:.5f}, E[tau_B]={sub_h:10.2f}  (SHIFTS {sub_h/base_h:.2f}x!)")


if __name__ == "__main__":
    analyze_multi_output_k_mm(3, max_S=5, allow_slide=True)
    analyze_stacked_pyramid_recomp(2, max_S=5)
    analyze_stacked_pyramid_recomp(3, max_S=5)
    red_team_track_b_perturbations()
