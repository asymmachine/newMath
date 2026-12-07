#!/usr/bin/env python3
"""
Exact black-pebbling-with-sliding solver (pure Python 3.9, no numpy).
Part 2: Test parallel/tree composition of K_{m,m} gadgets and recursive RG DAGs.
"""

import heapq


def popcount(x: int) -> int:
    return bin(x).count("1")


def solve_pebbling(n: int, preds: list, outputs: list, S: int, mode: str = "visit"):
    pred_masks = [0] * n
    for v in range(n):
        m = 0
        for u in preds[v]:
            m |= (1 << u)
        pred_masks[v] = m

    out_idx = {v: i for i, v in enumerate(outputs)}
    num_out = len(outputs)
    all_out_mask = (1 << num_out) - 1
    coexist_target = 0
    for v in outputs:
        coexist_target |= (1 << v)

    start = (0, 0)
    dist = {start: (0, 0)}
    pq = [(0, 0, start)]

    while pq:
        pl, st, state = heapq.heappop(pq)
        if (pl, st) != dist.get(state):
            continue
        C, vis = state
        if mode == "visit":
            if vis == all_out_mask:
                return (pl, st)
        else:
            if (C & coexist_target) == coexist_target:
                return (pl, st)

        sz = popcount(C)

        # Remove
        tmp = C
        while tmp:
            lsb = tmp & -tmp
            nC = C ^ lsb
            nstate = (nC, vis)
            ncost = (pl, st + 1)
            if ncost < dist.get(nstate, (10**9, 10**9)):
                dist[nstate] = ncost
                heapq.heappush(pq, (ncost[0], ncost[1], nstate))
            tmp ^= lsb

        # Place / Slide
        for v in range(n):
            if (C >> v) & 1:
                continue
            pm = pred_masks[v]
            if (C & pm) != pm:
                continue
            nvis = vis
            if mode == "visit" and v in out_idx:
                nvis = vis | (1 << out_idx[v])

            if sz + 1 <= S:
                nC = C | (1 << v)
                nstate = (nC, nvis)
                ncost = (pl + 1, st + 1)
                if ncost < dist.get(nstate, (10**9, 10**9)):
                    dist[nstate] = ncost
                    heapq.heappush(pq, (ncost[0], ncost[1], nstate))

            tmp = pm
            while tmp:
                lsb = tmp & -tmp
                nC = (C ^ lsb) | (1 << v)
                nstate = (nC, nvis)
                ncost = (pl + 1, st + 1)
                if ncost < dist.get(nstate, (10**9, 10**9)):
                    dist[nstate] = ncost
                    heapq.heappush(pq, (ncost[0], ncost[1], nstate))
                tmp ^= lsb

    return None


def build_binary_tree_of_kmm(m: int, h: int):
    """
    Complete binary tree of height h where each tree-node is a block of m vertices,
    and each internal block's m vertices depend on all 2m vertices of its two child blocks.
    Height h=1: 2 leaf blocks (2m vertices) + 1 root block (m vertices) = 3m vertices (K_{2m, m}).
    Height h=2: 4 leaf blocks + 2 mid blocks + 1 root block = 7m vertices.
    """
    num_blocks = (1 << (h + 1)) - 1
    n = num_blocks * m
    preds = [[] for _ in range(n)]
    # Block 0 is root, children of b are 2b+1 and 2b+2
    for b in range(num_blocks):
        left = 2 * b + 1
        right = 2 * b + 2
        if right < num_blocks:
            p = list(range(left * m, (left + 1) * m)) + list(range(right * m, (right + 1) * m))
            for i in range(m):
                preds[b * m + i] = p[:]
    outputs = list(range(0, m))
    return n, preds, outputs


def build_parallel_kmm_shared_inputs(m: int, k: int):
    """k parallel copies of K_{m,m} sharing the SAME m inputs (i.e. K_{m, km})."""
    n = (k + 1) * m
    preds = [[] for _ in range(n)]
    inputs = list(range(m))
    for v in range(m, n):
        preds[v] = inputs[:]
    outputs = list(range(m, n))
    return n, preds, outputs


def build_grate_2xL(L: int):
    """
    2-wide grid / grate? No, Carlson-Savage style:
    Wait: what about a 2-layer K_{m,m} where layer 2 has in-degree 2 (a single K_{2,2} on top of K_{m,m})?
    No, let's test the classic Carlson-Savage / Paul-Tarjan-Celoni recursive DAG:
    G_1 = K_{2,2} (2 inputs, 2 outputs).
    Actually let's test:
      - Stacked K_{2,2} WITH skip edges from V_0 to V_L (so V_0 must be reused!).
      - Specifically: L layers V_0, ..., V_L of size 2; V_l depends on V_{l-1}, AND V_L ALSO depends on V_0!
    """
    m = 2
    n = (L + 1) * m
    preds = [[] for _ in range(n)]
    for l in range(1, L + 1):
        prev_layer = list(range((l - 1) * m, l * m))
        for i in range(m):
            preds[l * m + i] = prev_layer[:]
    if L >= 2:
        for i in range(m):
            preds[L * m + i] = sorted(set(preds[L * m + i] + [0, 1]))
    outputs = list(range(L * m, (L + 1) * m))
    return n, preds, outputs


def build_carlson_savage_chain(k: int, r: int):
    """
    Carlson-Savage C(k, r) simplified:
    k chains of length r, where chain j's i-th vertex depends on (j, i-1) and...
    Actually, the simplest recursive DAG with exponential T(L, S) at S_min is
    the Hopcroft-Paul-Valiant / Lengauer-Tarjan "recursive pyramid-chain" or
    "stacked K_{2,2} with spine" (Paul-Tarjan 1978):
      - Level 0: single chain of length m? No, let's test a 2-chain bit-reversal
        AND a 3-chain / L-level nested bit-reversal!
    Wait: let's test L-level nested K_{2,2} where each edge of a path/tree is expanded,
    OR Carlson-Savage: k levels, each level has a chain of length r, and every vertex
    in level l depends on the previous vertex in level l AND the corresponding vertex in level l-1?
    No, that's a grid! Let's test a 2D grid G_{r, c} (r rows, c cols, single sink)!
    """
    n = k * r
    preds = [[] for _ in range(n)]
    for i in range(k):
        for j in range(r):
            p = []
            if i > 0:
                p.append((i - 1) * r + j)
            if j > 0:
                p.append(i * r + (j - 1))
            preds[i * r + j] = p
    return n, preds, [n - 1]


def report(name, n, preds, outputs, S_range, mode="visit"):
    print(f"=== {name} (|V|={n}, |W|={len(outputs)}, mode={mode}) ===")
    S_min = None
    S_c = None
    for S in S_range:
        res = solve_pebbling(n, preds, outputs, S, mode=mode)
        if res is None:
            print(f"  S={S}: INFEASIBLE")
        else:
            pl, st = res
            recomp = pl - n
            rho = recomp / n
            if S_min is None:
                S_min = S
            if recomp == 0 and S_c is None:
                S_c = S
            print(f"  S={S}: min_placements={pl}, recomp={recomp}, rho={rho:.4f}, min_steps={st}")
            if recomp == 0 and S >= (S_min or 0) + 1:
                break
    dS = (S_c - S_min) if (S_min is not None and S_c is not None) else None
    print(f"  --> S_min={S_min}, S_c={S_c}, Delta_S={dS}\n")


if __name__ == "__main__":
    print("--- Binary Tree of K_{m,m} (K_{2m,m} internal nodes) ---")
    for m, h in [(1, 2), (2, 1), (2, 2)]:
        n, preds, outputs = build_binary_tree_of_kmm(m, h)
        if n <= 14:
            report(f"BinTree(m={m}, h={h})", n, preds, outputs, range(2 * m, 4 * m + 2), mode="visit")

    print("--- Parallel K_{m,m} sharing inputs (K_{m, km}) ---")
    for m, k in [(2, 2), (2, 3), (3, 2)]:
        n, preds, outputs = build_parallel_kmm_shared_inputs(m, k)
        report(f"K_{{{m},{k*m}}}", n, preds, outputs, range(m, m + 3), mode="visit")

    print("--- Stacked K_{2,2} with skip V_0 -> V_L ---")
    for L in [2, 3]:
        n, preds, outputs = build_grate_2xL(L)
        report(f"K_{{2,2}}^({L})+skip", n, preds, outputs, range(3, 7), mode="visit")

    print("--- 2D Grid G_{k,r} ---")
    for k, r in [(2, 3), (3, 3), (3, 4)]:
        n, preds, outputs = build_carlson_savage_chain(k, r)
        report(f"Grid {k}x{r}", n, preds, outputs, range(2, 6), mode="visit")
