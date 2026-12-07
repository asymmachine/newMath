#!/usr/bin/env python3
"""
Exact BFS / 0-1 BFS pebbling analyzer for hard-graph families (Track 5).
Pure Python 3.9, uses bin(x).count('1'), no numpy.

Rules (matching Mathmatica/SeparatorRecomputation.lean):
- Black pebbling on a DAG G = (V, E), |V| = n, vertices 0..n-1.
- A configuration is an n-bit mask C with popcount(C) <= S.
- Moves from C:
  1. place(v): if v not in C, preds[v] subset C, and popcount(C) + 1 <= S -> C | (1 << v).
     Cost: 1 step, 1 placement.
  2. slide(u, v) [only if allow_slide=True]: if v not in C, preds[v] subset C, u in preds[v]
     -> (C ^ (1 << u)) | (1 << v).
     Cost: 1 step, 1 placement.
  3. remove(u): if u in C -> C ^ (1 << u).
     Cost: 1 step, 0 placements.
- Start: C = 0.
- Completion:
  - Single-sink: sink in C.
  - Multi-output Visit-All: all outputs in O have been pebbled at least once.
"""

from collections import deque
import time


def popcount(x: int) -> int:
    return bin(x).count("1")


def solve_pebbling(n, preds, outputs, S, allow_slide=True, max_states=2_000_000):
    """
    Computes exact:
      - min_steps: minimum total moves (place + slide + remove) to Visit-All outputs
      - min_placements: minimum placement moves (place + slide) to Visit-All outputs
    using BFS (for min_steps) and 0-1 BFS (for min_placements).
    """
    pred_masks = [0] * n
    pred_lists = [list(p) for p in preds]
    for v in range(n):
        m = 0
        for u in pred_lists[v]:
            m |= (1 << u)
        pred_masks[v] = m

    outputs = list(outputs)
    num_out = len(outputs)
    out_bit = {v: i for i, v in enumerate(outputs)}
    all_out_mask = (1 << num_out) - 1
    single_sink = (num_out == 1)
    sink_v = outputs[0] if single_sink else -1

    def run_bfs(zero_one=False):
        start_state = 0
        dist = {start_state: 0}
        dq = deque([start_state])
        best = None

        while dq:
            state = dq.popleft()
            d = dist[state]
            if best is not None and d >= best:
                if not zero_one:
                    break
                continue

            if single_sink:
                cfg = state
                vis = 0
            else:
                cfg = state >> num_out
                vis = state & all_out_mask

            if single_sink:
                if (cfg >> sink_v) & 1:
                    return d, len(dist)
            else:
                if vis == all_out_mask:
                    return d, len(dist)

            pc = popcount(cfg)

            # 1. Remove moves
            rem_cost = 0 if zero_one else 1
            nd_rem = d + rem_cost
            tmp = cfg
            while tmp:
                lsb = tmp & -tmp
                ncfg = cfg ^ lsb
                nstate = ncfg if single_sink else ((ncfg << num_out) | vis)
                prev = dist.get(nstate)
                if prev is None or nd_rem < prev:
                    dist[nstate] = nd_rem
                    if zero_one:
                        dq.appendleft(nstate)
                    else:
                        dq.append(nstate)
                tmp ^= lsb

            # 2. Place and Slide moves
            nd_pl = d + 1
            for v in range(n):
                vbit = 1 << v
                if cfg & vbit:
                    continue
                pm = pred_masks[v]
                if (cfg & pm) != pm:
                    continue

                nvis = vis
                if not single_sink and v in out_bit:
                    nvis = vis | (1 << out_bit[v])

                # Place
                if pc + 1 <= S:
                    ncfg = cfg | vbit
                    nstate = ncfg if single_sink else ((ncfg << num_out) | nvis)
                    prev = dist.get(nstate)
                    if prev is None or nd_pl < prev:
                        dist[nstate] = nd_pl
                        dq.append(nstate)
                        if single_sink and v == sink_v:
                            if best is None or nd_pl < best:
                                best = nd_pl
                        elif not single_sink and nvis == all_out_mask:
                            if best is None or nd_pl < best:
                                best = nd_pl

                # Slide
                if allow_slide and pm != 0:
                    for u in pred_lists[v]:
                        ncfg = (cfg ^ (1 << u)) | vbit
                        nstate = ncfg if single_sink else ((ncfg << num_out) | nvis)
                        prev = dist.get(nstate)
                        if prev is None or nd_pl < prev:
                            dist[nstate] = nd_pl
                            dq.append(nstate)
                            if single_sink and v == sink_v:
                                if best is None or nd_pl < best:
                                    best = nd_pl
                            elif not single_sink and nvis == all_out_mask:
                                if best is None or nd_pl < best:
                                    best = nd_pl

            if len(dist) > max_states:
                return None, len(dist)

        return best, len(dist)

    min_steps, st1 = run_bfs(zero_one=False)
    if min_steps is None:
        return None, None, st1
    min_pl, st2 = run_bfs(zero_one=True)
    return min_steps, min_pl, max(st1, st2)


# ============================================================================
# Graph Constructors
# ============================================================================

def build_reversed_chain(N):
    """
    Reversed-Chain DAG R_rev(N):
      x_0 -> x_1 -> ... -> x_{N-1}
      y_0 -> y_1 -> ... -> y_{N-1}
      x_{N-1-j} -> y_j  for j = 0..N-1.
    Vertices: 0..N-1 are x_i; N..2N-1 are y_j.
    Single sink: y_{N-1} = 2N-1.
    """
    n = 2 * N
    preds = [[] for _ in range(n)]
    for i in range(1, N):
        preds[i].append(i - 1)
    for j in range(N):
        if j > 0:
            preds[N + j].append(N + j - 1)
        preds[N + j].append(N - 1 - j)
    return n, preds, [2 * N - 1]


def bit_reverse(x, k):
    r = 0
    for _ in range(k):
        r = (r << 1) | (x & 1)
        x >>= 1
    return r


def build_bit_reversal(k):
    """
    Bit-Reversal DAG G_BR(k) (Lengauer-Tarjan 1982):
      N = 2^k, |V| = 2N.
      x_0 -> ... -> x_{N-1}, y_0 -> ... -> y_{N-1}
      x_{rev_k(j)} -> y_j  for j = 0..N-1.
    Single sink: y_{N-1} = 2N-1.
    """
    N = 1 << k
    n = 2 * N
    preds = [[] for _ in range(n)]
    for i in range(1, N):
        preds[i].append(i - 1)
    for j in range(N):
        if j > 0:
            preds[N + j].append(N + j - 1)
        preds[N + j].append(bit_reverse(j, k))
    return n, preds, [2 * N - 1]


def build_butterfly(k):
    """
    Butterfly (FFT) DAG B_k:
      Layers r = 0..k, width N = 2^k, |V| = (k+1)*2^k.
      (r, i) has preds (r-1, i) and (r-1, i ^ (1 << (r-1))).
      Multi-output Visit-All on layer k.
    """
    N = 1 << k
    n = (k + 1) * N
    preds = [[] for _ in range(n)]
    for r in range(1, k + 1):
        stride = 1 << (r - 1)
        for i in range(N):
            v = r * N + i
            preds[v].append((r - 1) * N + i)
            preds[v].append((r - 1) * N + (i ^ stride))
    outputs = [k * N + i for i in range(N)]
    return n, preds, outputs


def build_stacked_pyramid_cross(h):
    """
    Stacked Pyramid with Cross-Edges SP_h:
      Bottom pyramid P_{h-1} of height h-1 (|V| = h(h+1)/2), apex a_1.
      Top pyramid P_h of height h (|V| = (h+1)(h+2)/2), leaves b_0..b_h, apex a_2.
      Cross-edges: a_1 -> b_0 and a_1 -> b_h.
    Single sink: a_2.
    |V| = (h+1)^2.
    """
    idx1 = {}
    cur = 0
    for r in range(h):
        for c in range(h - r):
            idx1[(r, c)] = cur
            cur += 1
    a1 = idx1[(h - 1, 0)]

    idx2 = {}
    for r in range(h + 1):
        for c in range(h - r + 1):
            idx2[(r, c)] = cur
            cur += 1
    a2 = idx2[(h, 0)]

    n = cur
    preds = [[] for _ in range(n)]
    for r in range(1, h):
        for c in range(h - r):
            preds[idx1[(r, c)]].extend([idx1[(r - 1, c)], idx1[(r - 1, c + 1)]])
    for r in range(1, h + 1):
        for c in range(h - r + 1):
            preds[idx2[(r, c)]].extend([idx2[(r - 1, c)], idx2[(r - 1, c + 1)]])
    preds[idx2[(0, 0)]].append(a1)
    preds[idx2[(0, h)]].append(a1)
    return n, preds, [a2]


# ============================================================================
# Exact DP Recurrence for Reversed-Chain R_rev(N) (with sliding)
# ============================================================================

def rev_chain_dp_min_pl(N, S):
    """
    Exact DP for min_placements(R_rev(N), S) with sliding.
    Let F(m, k) = minimum x-placements to visit x_{m-1}, ..., x_0 in reverse order
    when 1 pebble is already occupied on the y-chain, leaving k = S - 1 pebbles
    for the x-chain (starting with 0 pebbles on x).
      - F(0, k) = 0
      - F(m, 1) = m*(m+1)//2
      - For k >= 2, m <= k: F(m, k) = m
      - For k >= 2, m > k:
          Choose checkpoint at index c (1 <= c <= m - 1, meaning we walk x_0..x_{c-1}
          with c placements, keep 1 pebble on x_{c-1}, then solve the suffix of length
          m - c with k - 1 pebbles on x [using x_{c-1} as the already-pebbled predecessor
          for x_c], then after x_{c-1} is consumed by y, solve the prefix of length c - 1
          with all k pebbles on x):
          F(m, k) = min_{1 <= c <= m - 1} [ c + F(m - c, k - 1) + F(c - 1, k) ]
    Wait: for the top-level problem R_rev(N) with S pebbles:
      Before y_0 is pebbled, NO pebble is on the y-chain! So we have S pebbles on x
      to reach x_{N-1} and slide x_{N-1} -> y_0, keeping up to S - 1 pebbles on x!
      In particular, if we keep checkpoints on x during the initial walk to x_{N-1}:
      Equivalently, with sliding, the top-level x-placements T_top(N, S) is:
      - If S >= N: N
      - If S < N:
          We can walk x_0..x_{N-1} keeping a checkpoint at x_{c-1} (1 <= c <= N - 1),
          Wait: before y_0, we have S pebbles on x, so after placing a checkpoint at x_{c-1}
          we have S - 1 pebbles for the suffix of length N - c (still with NO y-pebble yet!).
          So: T_top(N, S) = min_{1 <= c <= N - 1} [ c + T_top(N - c, S - 1) + F(c - 1, S - 1) ]
          with base T_top(m, 1) = inf (except m=1 -> 1), and T_top(m, S) = m if S >= m!
          Wait: at S = 2, keeping a checkpoint at c = N - 1 leaves suffix length 1 with S-1=1
          pebble: walk x_0..x_{N-2} (N-1 placements), place x_{N-1} (1 placement), slide
          x_{N-1} -> y_0 (freeing 1 pebble, keeping x_{N-2}!), then slide y_0 -> y_1 using
          x_{N-2} (freeing x_{N-2}!), then solve prefix length N-2 with k = S-1 = 1 pebble!
          That gives (N - 1) + 1 + F(N - 2, 1) = N + (N-2)(N-1)//2!
    Total placements = N (for y_0..y_{N-1}) + T_top(N, S).
    """
    memo_F = {}

    def F(m, k):
        if m <= 0:
            return 0
        if k <= 0:
            return 10**9
        if k == 1:
            return m * (m + 1) // 2
        if m <= k:
            return m
        key = (m, k)
        if key in memo_F:
            return memo_F[key]
        best = 10**9
        for c in range(1, m):
            val = c + F(m - c, k - 1) + F(c - 1, k)
            if val < best:
                best = val
        memo_F[key] = best
        return best

    memo_T = {}

    def T_top(m, s):
        if m <= 0:
            return 0
        if s <= 0:
            return 10**9
        if m <= s:
            return m
        if s == 1:
            return 10**9
        key = (m, s)
        if key in memo_T:
            return memo_T[key]
        best = 10**9
        for c in range(1, m):
            val = c + T_top(m - c, s - 1) + F(c - 1, s - 1)
            if val < best:
                best = val
        memo_T[key] = best
        return best

    return N + T_top(N, S)


def analyze_family(name, n, preds, outputs, S_list, allow_slide=True, dp_fn=None):
    mode = "slide" if allow_slide else "no-slide"
    max_deg = max((len(p) for p in preds), default=0)
    print(f"\n=== {name} (|V|={n}, |O|={len(outputs)}, max_in_deg={max_deg}, {mode}) ===")
    hdr = f"{'S':>3} | {'T(S)':>6} | {'min_pl':>6} | {'recomp':>6} | {'rho':>8} | {'states':>8} | {'time':>6}"
    if dp_fn is not None:
        hdr += " | DP_match"
    print(hdr)
    print("-" * len(hdr))
    for S in S_list:
        t0 = time.time()
        ms, mp, st = solve_pebbling(n, preds, outputs, S, allow_slide=allow_slide)
        dt = time.time() - t0
        if ms is None:
            line = f"{S:>3} | {'INFEAS':>6} | {'-':>6} | {'-':>6} | {'-':>8} | {st:>8} | {dt:>5.2f}s"
            print(line)
        else:
            rec = mp - n
            rho = rec / n
            line = f"{S:>3} | {ms:>6} | {mp:>6} | {rec:>6} | {rho:>8.4f} | {st:>8} | {dt:>5.2f}s"
            if dp_fn is not None:
                dp_val = dp_fn(S)
                line += f" | {'OK' if dp_val == mp else f'DIFF({dp_val})'}"
            print(line)
            if rec == 0 and ms == n:
                break


if __name__ == "__main__":
    # 1. Reversed-Chain R_rev(N) - slide + DP verification
    for N in [2, 3, 4, 5, 6, 7, 8]:
        n, preds, outs = build_reversed_chain(N)
        analyze_family(
            f"Reversed-Chain R_rev({N})", n, preds, outs,
            range(1, N + 1), allow_slide=True,
            dp_fn=lambda S, N=N: rev_chain_dp_min_pl(N, S),
        )
    # Also R_rev(9) (|V|=18) for S = 2..5
    n, preds, outs = build_reversed_chain(9)
    analyze_family(
        "Reversed-Chain R_rev(9)", n, preds, outs,
        range(2, 6), allow_slide=True,
        dp_fn=lambda S: rev_chain_dp_min_pl(9, S),
    )

    # 1b. Reversed-Chain R_rev(N) - no-slide comparison
    for N in [3, 4, 5, 6]:
        n, preds, outs = build_reversed_chain(N)
        analyze_family(
            f"Reversed-Chain R_rev({N})", n, preds, outs,
            range(2, N + 2), allow_slide=False,
        )

    # 2. Bit-Reversal G_BR(k) - slide & no-slide
    for k in [1, 2, 3]:
        n, preds, outs = build_bit_reversal(k)
        N = 1 << k
        analyze_family(f"Bit-Reversal G_BR(k={k}, N={N})", n, preds, outs, range(1, N + 1), allow_slide=True)
    for k in [2, 3]:
        n, preds, outs = build_bit_reversal(k)
        N = 1 << k
        analyze_family(f"Bit-Reversal G_BR(k={k}, N={N})", n, preds, outs, range(2, N + 1), allow_slide=False)

    # 3. Butterfly B_k - slide & no-slide
    for k in [1, 2]:
        n, preds, outs = build_butterfly(k)
        N = 1 << k
        analyze_family(f"Butterfly B_{k}", n, preds, outs, range(k, N + 2), allow_slide=True)
        analyze_family(f"Butterfly B_{k}", n, preds, outs, range(k + 1, N + 3), allow_slide=False)

    # 4. Stacked Pyramid with Cross-Edges SP_h
    for h in [2, 3]:
        n, preds, outs = build_stacked_pyramid_cross(h)
        analyze_family(f"Stacked-Pyramid-Cross SP_{h}", n, preds, outs, range(h, h + 4), allow_slide=True)
        analyze_family(f"Stacked-Pyramid-Cross SP_{h}", n, preds, outs, range(h + 1, h + 5), allow_slide=False)
