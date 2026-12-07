#!/usr/bin/env python3
"""
Stage 1 Cross-Algorithm CSP Benchmark (Pure Python 3.9 + C csp_engine)
Tests Conjecture 1 against the hard kill criteria from theme_reassessment_memo.md:
  Kill 1 (Dynamical): Neither chi_PTS nor Delta_OGP achieves Spearman rho >= 0.75
                      with BOTH log(CDCL decisions) and log(WalkSAT flips) across
                      3-SAT and 3-XORSAT at n = 36..52.
  Kill 2 (Cross-Algo): Delta_OGP > 0 on both 3-SAT and 3-XORSAT while no computable
                       delta_alg separates (c)-easy (3-XORSAT/Tseitin) from (c)-hard
                       (3-SAT) with AUROC >= 0.95 at n >= 36.
"""

import csv
import math
import os
import random
import statistics
import subprocess
import sys
import time

SCRATCH = os.path.dirname(os.path.abspath(__file__))
ENGINE = os.path.join(SCRATCH, "csp_engine")
CSV_OUT = os.path.join(SCRATCH, "stage1_results.csv")


def gen_planted_ksat(n, k, alpha, rng):
    """Planted k-SAT: uniform random assignment x*, sample m clauses satisfied by x*."""
    planted = [rng.randint(0, 1) for _ in range(n)]
    m = int(round(alpha * n))
    clauses = []
    for _ in range(m):
        while True:
            vs = rng.sample(range(n), k)
            signs = [rng.randint(0, 1) for _ in range(k)]  # 0=pos, 1=neg
            # Check satisfied by planted
            if any((planted[v] ^ s) == 1 for v, s in zip(vs, signs)):
                cl = [-(v + 1) if s else (v + 1) for v, s in zip(vs, signs)]
                clauses.append(cl)
                break
    return planted, clauses


def xor_to_cnf(vs, rhs):
    """Expand sum_{v in vs} x_v = rhs (mod 2) into 2^(k-1) CNF clauses."""
    k = len(vs)
    clauses = []
    for mask in range(1 << k):
        # Clause forbids assignment where x_i = ((mask >> i) & 1)
        # Forbidden iff parity(mask) != rhs
        if (bin(mask).count("1") & 1) != rhs:
            cl = []
            for i, v in enumerate(vs):
                # To forbid x_i = 1, include literal -(v+1); to forbid x_i = 0, include +(v+1)
                if (mask >> i) & 1:
                    cl.append(-(v + 1))
                else:
                    cl.append(v + 1)
            clauses.append(cl)
    return clauses


def gen_planted_3xorsat(n, alpha, rng):
    """Planted 3-XORSAT: m_xor = round(alpha * n) distinct 3-XOR equations satisfied by x*."""
    planted = [rng.randint(0, 1) for _ in range(n)]
    m_xor = int(round(alpha * n))
    seen = set()
    clauses = []
    while len(seen) < m_xor:
        vs = tuple(sorted(rng.sample(range(n), 3)))
        if vs in seen:
            continue
        seen.add(vs)
        rhs = (planted[vs[0]] ^ planted[vs[1]] ^ planted[vs[2]]) & 1
        clauses.extend(xor_to_cnf(vs, rhs))
    return planted, clauses


def gen_random_3regular_graph(n_verts, rng):
    """Generate a simple random 3-regular graph on n_verts (must be even >= 4)."""
    assert n_verts % 2 == 0 and n_verts >= 4
    for _ in range(2000):
        stubs = []
        for v in range(n_verts):
            stubs.extend([v, v, v])
        rng.shuffle(stubs)
        edges = set()
        ok = True
        for i in range(0, len(stubs), 2):
            u, v = stubs[i], stubs[i + 1]
            if u == v:
                ok = False
                break
            e = (u, v) if u < v else (v, u)
            if e in edges:
                ok = False
                break
            edges.add(e)
        if ok:
            return sorted(edges)
    raise RuntimeError("Failed to sample simple 3-regular graph")


def gen_tseitin_3reg(target_n_vars, rng, sat=True):
    """Tseitin formula on random 3-regular graph with ~target_n_vars edge variables.
    Each vertex has degree 3, so |E| = 3*|V|/2. Choose even |V| so |E| is closest to target_n_vars.
    """
    n_verts = max(4, 2 * int(round(target_n_vars / 3.0)))
    edges = gen_random_3regular_graph(n_verts, rng)
    n_vars = len(edges)
    inc = [[] for _ in range(n_verts)]
    for eid, (u, v) in enumerate(edges):
        inc[u].append(eid)
        inc[v].append(eid)
    planted = [rng.randint(0, 1) for _ in range(n_vars)]
    clauses = []
    for v in range(n_verts):
        ev = inc[v]
        rhs = (planted[ev[0]] ^ planted[ev[1]] ^ planted[ev[2]]) & 1
        if (not sat) and v == 0:
            rhs ^= 1  # Flip vertex 0 parity -> odd total charge -> UNSAT
        clauses.extend(xor_to_cnf(ev, rhs))
    return n_vars, (planted if sat else None), clauses


def verify_engine_correctness():
    """Cross-check C CDCL solver against brute-force truth table on 50 random n=12 instances."""
    rng = random.Random(12345)
    proc = subprocess.Popen(
        [ENGINE], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
    )
    mismatches = 0
    for idx in range(50):
        n = 12
        # Unplanted random 3-SAT near threshold alpha=4.26 (mix of SAT and UNSAT)
        m = 51
        clauses = []
        for _ in range(m):
            vs = rng.sample(range(n), 3)
            cl = [-(v + 1) if rng.randint(0, 1) else (v + 1) for v in vs]
            clauses.append(cl)
        # Brute-force SAT check
        bf_sat = 0
        for mask in range(1 << n):
            ok = True
            for cl in clauses:
                if not any((((mask >> (abs(l) - 1)) & 1) == (1 if l > 0 else 0)) for l in cl):
                    ok = False
                    break
            if ok:
                bf_sat = 1
                break
        lines = [f"{n} {len(clauses)} {idx + 1} 0"]
        for cl in clauses:
            lines.append(f"{len(cl)} " + " ".join(str(x) for x in cl))
        proc.stdin.write("\n".join(lines) + "\n")
        proc.stdin.flush()
        out = proc.stdout.readline().strip().split()
        cdcl_res = int(out[0])
        if cdcl_res != bf_sat:
            mismatches += 1
    proc.stdin.close()
    proc.wait()
    if mismatches != 0:
        raise RuntimeError(f"CDCL correctness FAILED: {mismatches}/50 mismatches!")
    print("[Sanity Check] CDCL vs brute-force truth table (n=12, 50 random 3-SAT): 50/50 EXACT MATCH")


def rank_with_ties(xs):
    """Average ranks (1-indexed) for Spearman correlation."""
    n = len(xs)
    order = sorted(range(n), key=lambda i: xs[i])
    ranks = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and xs[order[j + 1]] == xs[order[i]]:
            j += 1
        avg_r = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            ranks[order[k]] = avg_r
        i = j + 1
    return ranks


def spearman(xs, ys):
    """Exact Spearman rank correlation."""
    n = len(xs)
    if n < 3:
        return float("nan")
    rx = rank_with_ties(xs)
    ry = rank_with_ties(ys)
    mx = sum(rx) / n
    my = sum(ry) / n
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    dx = math.sqrt(sum((a - mx) ** 2 for a in rx))
    dy = math.sqrt(sum((b - my) ** 2 for b in ry))
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / (dx * dy)


def compute_auroc(scores_pos, scores_neg):
    """Exact Mann-Whitney AUROC (higher score = positive class, e.g. c-hard 3-SAT)."""
    if not scores_pos or not scores_neg:
        return float("nan")
    wins = 0.0
    for p in scores_pos:
        for q in scores_neg:
            if p > q:
                wins += 1.0
            elif p == q:
                wins += 0.5
    return wins / (len(scores_pos) * len(scores_neg))


def run_benchmark():
    verify_engine_correctness()

    t0 = time.time()
    rng = random.Random(20261127)
    sizes = [20, 28, 36, 44, 52]
    n_inst = 100

    configs = [
        ("2SAT", 0.80), ("2SAT", 1.00), ("2SAT", 1.20),
        ("3SAT", 3.20), ("3SAT", 3.86), ("3SAT", 4.26),
        ("3XORSAT", 0.70), ("3XORSAT", 0.82), ("3XORSAT", 0.91),
        ("Tseitin_SAT", 1.00), ("Tseitin_UNSAT", 1.00),
    ]

    proc = subprocess.Popen(
        [ENGINE], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
    )

    rows = []
    for fam, alpha in configs:
        for n in sizes:
            for inst_id in range(n_inst):
                if fam == "2SAT":
                    planted, clauses = gen_planted_ksat(n, 2, alpha, rng)
                    n_actual = n
                elif fam == "3SAT":
                    planted, clauses = gen_planted_ksat(n, 3, alpha, rng)
                    n_actual = n
                elif fam == "3XORSAT":
                    planted, clauses = gen_planted_3xorsat(n, alpha, rng)
                    n_actual = n
                elif fam == "Tseitin_SAT":
                    n_actual, planted, clauses = gen_tseitin_3reg(n, rng, sat=True)
                elif fam == "Tseitin_UNSAT":
                    n_actual, planted, clauses = gen_tseitin_3reg(n, rng, sat=False)

                seed = rng.randint(1, (1 << 62) - 1)
                has_p = 1 if planted is not None else 0
                lines = [f"{n_actual} {len(clauses)} {seed} {has_p}"]
                if has_p:
                    lines.append(" ".join(str(b) for b in planted))
                for cl in clauses:
                    lines.append(f"{len(cl)} " + " ".join(str(x) for x in cl))
                proc.stdin.write("\n".join(lines) + "\n")
                proc.stdin.flush()
                parts = proc.stdout.readline().strip().split()
                if len(parts) != 15:
                    raise RuntimeError(f"Bad engine output: {parts}")

                cdcl_res = int(parts[0])
                cdcl_dec = int(parts[1])
                cdcl_confl = int(parts[2])
                avg_lw = float(parts[3])
                max_lw = int(parts[4])
                ws_flips = int(parts[5])
                delta_alg = float(parts[6])
                n_xors = int(parts[7])
                gauss_sat = int(parts[8])
                gauss_ops = int(parts[9])
                chi_r2 = float(parts[10])
                chi_r3 = float(parts[11])
                delta_ogp = float(parts[12])
                n_dist = int(parts[13])
                mean_ov = float(parts[14])

                rows.append({
                    "family": fam, "alpha": alpha, "n_target": n, "n_actual": n_actual,
                    "inst": inst_id, "cdcl_res": cdcl_res, "cdcl_dec": cdcl_dec,
                    "cdcl_confl": cdcl_confl, "avg_lw": avg_lw, "max_lw": max_lw,
                    "ws_flips": ws_flips, "delta_alg": delta_alg, "n_xors": n_xors,
                    "gauss_sat": gauss_sat, "gauss_ops": gauss_ops,
                    "chi_r2": chi_r2, "chi_r3": chi_r3,
                    "delta_ogp": delta_ogp, "n_dist": n_dist, "mean_ov": mean_ov,
                })

    proc.stdin.close()
    proc.wait()
    elapsed = time.time() - t0
    print(f"[Completed] {len(rows)} instances in {elapsed:.2f}s\n")

    # Save full CSV
    with open(CSV_OUT, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)

    # Summary Table at n = 36 and n = 52
    print("=== SUMMARY TABLE (Medians over 100 instances at n=36 and n=52) ===")
    hdr = f"{'Family':14s} {'alpha':5s} {'n':3s} | {'CDCL_dec':8s} {'WS_flip':8s} {'WS_ok%':6s} {'Gauss':6s} | {'d_alg':6s} {'chi_r2':6s} {'chi_r3':6s} {'D_OGP':6s} {'#sols':5s} {'maxW':4s}"
    print(hdr)
    print("-" * len(hdr))
    for fam, alpha in configs:
        for n in [36, 52]:
            sub = [r for r in rows if r["family"] == fam and r["alpha"] == alpha and r["n_target"] == n]
            med_dec = statistics.median(r["cdcl_dec"] for r in sub)
            ws_vals = [r["ws_flips"] if r["ws_flips"] >= 0 else 200000 for r in sub]
            med_ws = statistics.median(ws_vals)
            ws_ok = 100.0 * sum(1 for r in sub if r["ws_flips"] >= 0) / len(sub)
            med_g = statistics.median(r["gauss_ops"] for r in sub)
            med_da = statistics.median(r["delta_alg"] for r in sub)
            med_c2 = statistics.median(r["chi_r2"] for r in sub)
            med_c3 = statistics.median(r["chi_r3"] for r in sub)
            med_ogp = statistics.median(r["delta_ogp"] for r in sub)
            med_nd = statistics.median(r["n_dist"] for r in sub)
            med_mw = statistics.median(r["max_lw"] for r in sub)
            print(f"{fam:14s} {alpha:5.2f} {n:3d} | {med_dec:8.1f} {med_ws:8.1f} {ws_ok:5.1f}% {med_g:6.1f} | {med_da:6.3f} {med_c2:6.3f} {med_c3:6.3f} {med_ogp:6.3f} {med_nd:5.1f} {med_mw:4.1f}")

    # Scaling table across n=20..52 for critical regimes
    print("\n=== SCALING ACROSS n = 20..52 (Median CDCL decisions / WalkSAT flips / chi_r3 / D_OGP) ===")
    for fam, alpha in [("2SAT", 1.00), ("3SAT", 3.86), ("3SAT", 4.26), ("3XORSAT", 0.82), ("3XORSAT", 0.91), ("Tseitin_SAT", 1.00), ("Tseitin_UNSAT", 1.00)]:
        parts_s = []
        for n in sizes:
            sub = [r for r in rows if r["family"] == fam and r["alpha"] == alpha and r["n_target"] == n]
            md = statistics.median(r["cdcl_dec"] for r in sub)
            mw = statistics.median(r["ws_flips"] if r["ws_flips"] >= 0 else 200000 for r in sub)
            mc = statistics.median(r["chi_r3"] for r in sub)
            mo = statistics.median(r["delta_ogp"] for r in sub)
            parts_s.append(f"n={n}:({md:.0f},{mw:.0f},{mc:.2f},{mo:.2f})")
        print(f"{fam:14s} a={alpha:.2f} | " + " | ".join(parts_s))

    # =========================================================================
    # HARD KILL CRITERIA EVALUATION (n = 36, 44, 52)
    # =========================================================================
    print("\n=== HARD KILL CRITERION 1: SPEARMAN CORRELATION AT n in {36, 44, 52} ===")
    print("(Threshold: rho >= 0.75 with BOTH log(1+CDCL_dec) and log(1+WS_flips))")
    for label, flt in [
        ("Pooled (3SAT + 3XORSAT, n=36..52)", lambda r: r["family"] in ("3SAT", "3XORSAT") and r["n_target"] >= 36),
        ("3SAT only (n=36..52)",              lambda r: r["family"] == "3SAT" and r["n_target"] >= 36),
        ("3XORSAT only (n=36..52)",           lambda r: r["family"] == "3XORSAT" and r["n_target"] >= 36),
        ("All planted (2SAT+3SAT+3XORSAT+Tseitin_SAT, n=36..52)", lambda r: r["family"] != "Tseitin_UNSAT" and r["n_target"] >= 36),
        ("Pooled (3SAT + 3XORSAT, n=52 only)",lambda r: r["family"] in ("3SAT", "3XORSAT") and r["n_target"] == 52),
    ]:
        sub = [r for r in rows if flt(r)]
        y_cdcl = [math.log(1.0 + r["cdcl_dec"]) for r in sub]
        y_ws = [math.log(1.0 + (r["ws_flips"] if r["ws_flips"] >= 0 else 200000)) for r in sub]
        print(f"\n  [{label}] (N = {len(sub)})")
        for obs in ["chi_r2", "chi_r3", "delta_ogp", "max_lw"]:
            xs = [r[obs] for r in sub]
            rc = spearman(xs, y_cdcl)
            rw = spearman(xs, y_ws)
            verdict = "PASS (>=0.75 BOTH)" if (rc >= 0.75 and rw >= 0.75) else "FAIL"
            print(f"    {obs:10s}: rho(CDCL) = {rc:+.4f}, rho(WalkSAT) = {rw:+.4f}  --> {verdict}")

    print("\n=== HARD KILL CRITERION 2: CROSS-ALGORITHM AUROC AT n in {36, 44, 52} ===")
    print("(Threshold: AUROC >= 0.95 separating c-hard 3SAT from c-easy 3XORSAT+Tseitin)")
    c_hard = [r["delta_alg"] for r in rows if r["family"] == "3SAT" and r["n_target"] >= 36]
    c_easy = [r["delta_alg"] for r in rows if r["family"] in ("3XORSAT", "Tseitin_SAT", "Tseitin_UNSAT") and r["n_target"] >= 36]
    auroc = compute_auroc(c_hard, c_easy)
    # Also check Delta_OGP > 0 fractions
    ogp_3sat = [r["delta_ogp"] for r in rows if r["family"] == "3SAT" and r["alpha"] >= 3.86 and r["n_target"] >= 36]
    ogp_xor = [r["delta_ogp"] for r in rows if r["family"] == "3XORSAT" and r["alpha"] >= 0.82 and r["n_target"] >= 36]
    print(f"  delta_alg AUROC (3SAT vs 3XORSAT+Tseitin, n>=36): {auroc:.6f}  --> {'PASS' if auroc >= 0.95 else 'FAIL'}")
    print(f"  3SAT (a>=3.86, n>=36) median D_OGP = {statistics.median(ogp_3sat):.4f}, frac(>0) = {100*sum(x>0 for x in ogp_3sat)/len(ogp_3sat):.1f}%")
    print(f"  3XORSAT (a>=0.82, n>=36) median D_OGP = {statistics.median(ogp_xor):.4f}, frac(>0) = {100*sum(x>0 for x in ogp_xor)/len(ogp_xor):.1f}%")


if __name__ == "__main__":
    run_benchmark()
