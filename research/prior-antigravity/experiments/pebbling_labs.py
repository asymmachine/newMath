#!/usr/bin/env python3
"""Exact exhaustive enumeration of bounded-space black-pebbling configuration graphs
for competing dynamical-to-complexity tracks (Track A: Separator/Capacity,
Track B: Conductance/Escape-Time, Track C: Computational RG). Pure Python (no numpy).
"""
from collections import deque


def make_single_pyramid(h):
    nodes = [(r, c) for r in range(h + 1) for c in range(r + 1)]
    idx = {v: i for i, v in enumerate(nodes)}
    preds = [[] for _ in nodes]
    for r in range(h):
        for c in range(r + 1):
            preds[idx[(r, c)]] = [idx[(r + 1, c)], idx[(r + 1, c + 1)]]
    return len(nodes), preds, idx[(0, 0)], f"SinglePyramid(h={h})"


def make_stacked_pyramids(h, k):
    """k cyclic layers of width w=h+1 below a height-h pyramid."""
    w = h + 1
    idx = {}
    preds = []
    for l in range(k + 1):
        for i in range(w):
            nid = len(preds)
            idx[('L', l, i)] = nid
            if l == 0:
                preds.append([])
            else:
                preds.append([idx[('L', l - 1, i)], idx[('L', l - 1, (i + 1) % w)]])
    for r in range(h - 1, -1, -1):
        for c in range(r + 1):
            nid = len(preds)
            idx[('P', r, c)] = nid
            lc = idx[('L', k, c)] if r + 1 == h else idx[('P', r + 1, c)]
            rc = idx[('L', k, c + 1)] if r + 1 == h else idx[('P', r + 1, c + 1)]
            preds.append([lc, rc])
    return len(preds), preds, idx[('P', 0, 0)], f"StackedPyr(h={h},k={k})"


def make_paul_tarjan_chain(k):
    """Stacked 2-to-2 superconcentrator / X-gadget chain of k layers (width 2->2,
    Wait: width 2 only needs 2 pebbles; use width 3 cyclic X-layers + 2-collector =
    classic Lengauer-Tarjan layered graph with w=3, k layers!)."""
    w = 3
    idx = {}
    preds = []
    for l in range(k + 1):
        for i in range(w):
            nid = len(preds)
            idx[(l, i)] = nid
            if l == 0:
                preds.append([])
            else:
                preds.append([idx[(l - 1, i)], idx[(l - 1, (i + 1) % w)]])
    # Collect top 3 nodes into 1 apex via 2 internal nodes
    r0 = len(preds)
    preds.append([idx[(k, 0)], idx[(k, 1)]])
    apex = len(preds)
    preds.append([r0, idx[(k, 2)]])
    return len(preds), preds, apex, f"LT_Layered(w=3,k={k})"


def make_double_pyramid(h):
    """Two height-h pyramids stacked apex-to-middle? Better: Lengauer-Tarjan
    'stacked pyramids' where a height-h pyramid's leaves are fed by k=1 cyclic layer,
    plus a 4-wide butterfly layer (B_2, 8 nodes + 3 collector = 11 nodes)."""
    # 4-input 2-stage butterfly (4 leaves -> 4 mid -> 4 top -> 3 collector = 15 nodes;
    # let's do 4 leaves -> 4 top -> 3 collector = 11 nodes, where top[i] = (L[i], L[i^1])?
    # Better: 4-input cyclic-shift layer: M[i] = (L[i], L[(i+1)%4]), T[i] = (M[i], M[(i+2)%4]),
    # then 3-node binary tree collector (15 nodes is fast for S <= 5!).
    preds = []
    # Layer 0: 4 leaves (0..3)
    for _ in range(4):
        preds.append([])
    # Layer 1: 4 nodes (4..7)
    for i in range(4):
        preds.append([i, (i + 1) % 4])
    # Layer 2: 4 nodes (8..11)
    for i in range(4):
        preds.append([4 + i, 4 + (i + 2) % 4])
    # Collector: 12=(8,9), 13=(10,11), 14=(12,13)
    preds.append([8, 9])
    preds.append([10, 11])
    preds.append([12, 13])
    return len(preds), preds, 14, "Butterfly4(L=2,N=15)"


def neighbors(mask, n, preds, S, allow_slide=True):
    pop = bin(mask).count('1')
    out = []
    # 1. Remove any pebble
    m = mask
    while m:
        lsb = m & -m
        out.append(mask ^ lsb)
        m ^= lsb
    # 2. Place / slide
    seen = set(out)
    for v in range(n):
        bit = 1 << v
        if mask & bit:
            continue
        ps = preds[v]
        if not ps:
            if pop < S:
                w = mask | bit
                if w not in seen:
                    seen.add(w)
                    out.append(w)
        else:
            if all(mask & (1 << p) for p in ps):
                if pop < S:
                    w = mask | bit
                    if w not in seen:
                        seen.add(w)
                        out.append(w)
                if allow_slide:
                    for p in ps:
                        w = (mask ^ (1 << p)) | bit
                        if w not in seen:
                            seen.add(w)
                            out.append(w)
    return out


def solve_hitting_time(non_term, nt_idx, adj_lists, max_iter=20000, tol=1e-7):
    """Gauss-Seidel solver for h[i] = 1 + (1/deg[i]) sum_{j in adj[i] cap non_term} h[j]."""
    m = len(non_term)
    h = [0.0] * m
    for it in range(max_iter):
        diff = 0.0
        for i in range(m):
            nbs = adj_lists[i]
            deg = len(nbs)
            s = 0.0
            for j in nbs:
                if j >= 0:
                    s += h[j]
            new_val = 1.0 + s / deg
            d = abs(new_val - h[i])
            if d > diff:
                diff = d
            h[i] = new_val
        if diff < tol:
            return h[nt_idx[0]], it + 1
    return h[nt_idx[0]], max_iter


def analyze_graph(n, preds, target, name, max_S=6, allow_slide=True):
    target_bit = 1 << target
    print(f"\n=== {name} (N={n}, slide={allow_slide}) ===")
    print(f"{'S':>2} | {'T_G(S)':>6} | {'Place':>5} | {'Recomp':>6} | {'|Q_reach|':>9} | {'Phi(B^c->B)':>11} | {'E[tau_B]':>10}")
    print("-" * 70)
    rows = []
    for S in range(1, max_S + 1):
        dist = {0: 0}
        parent = {0: None}
        q = deque([0])
        best_term = None
        while q:
            u = q.popleft()
            if u & target_bit:
                if best_term is None:
                    best_term = u
                continue
            d = dist[u]
            for w in neighbors(u, n, preds, S, allow_slide):
                if w not in dist:
                    dist[w] = d + 1
                    parent[w] = u
                    q.append(w)
        if best_term is None:
            print(f"{S:>2} | {'INF':>6} | {'-':>5} | {'-':>6} | {len(dist):>9} | {'0':>11} | {'INF':>10}")
            continue
        T_opt = dist[best_term]
        path = []
        cur = best_term
        while cur is not None:
            path.append(cur)
            cur = parent[cur]
        path.reverse()
        placed = []
        for a, b in zip(path, path[1:]):
            added = b & ~a
            if added:
                placed.append(added.bit_length() - 1)
        recomp = len(placed) - len(set(placed))

        non_term = [u for u in dist if not (u & target_bit)]
        nt_idx = {u: i for i, u in enumerate(non_term)}
        total_out = 0
        cross_out = 0
        adj_lists = []
        for u in non_term:
            nbs = neighbors(u, n, preds, S, allow_slide)
            total_out += len(nbs)
            mapped = []
            for w in nbs:
                if w & target_bit:
                    cross_out += 1
                    mapped.append(-1)
                else:
                    mapped.append(nt_idx[w])
            adj_lists.append(mapped)
        phi = cross_out / total_out if total_out > 0 else 0.0
        if len(non_term) <= 1500:
            e_tau, iters = solve_hitting_time(non_term, nt_idx, adj_lists)
            e_str = f"{e_tau:10.2f}"
        else:
            e_tau = None
            e_str = "   >1500st"
        print(f"{S:>2} | {T_opt:>6} | {len(placed):>5} | {recomp:>6} | {len(dist):>9} | {phi:>11.5f} | {e_str}")
        rows.append((S, T_opt, len(placed), recomp, len(dist), phi, e_tau))
    return rows


if __name__ == "__main__":
    # Negative control: Single Pyramid h=2 (slide vs no-slide)
    analyze_graph(*make_single_pyramid(2), max_S=5, allow_slide=True)
    analyze_graph(*make_single_pyramid(2), max_S=5, allow_slide=False)

    # Stacked Pyramids (h=2, k=1,2) & LT Layered (w=3, k=1,2,3)
    analyze_graph(*make_stacked_pyramids(2, 1), max_S=6, allow_slide=True)
    analyze_graph(*make_stacked_pyramids(2, 2), max_S=6, allow_slide=True)
    analyze_graph(*make_paul_tarjan_chain(1), max_S=6, allow_slide=True)
    analyze_graph(*make_paul_tarjan_chain(2), max_S=6, allow_slide=True)
    analyze_graph(*make_paul_tarjan_chain(3), max_S=6, allow_slide=True)

    # 4-wide Butterfly (N=15)
    analyze_graph(*make_double_pyramid(2), max_S=6, allow_slide=True)
