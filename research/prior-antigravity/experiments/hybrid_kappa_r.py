#!/usr/bin/env python3
"""
Exact computation of kappa_r^conj(R) and kappa_r^lin(R) on small Boolean relations
R subseteq {0,1}^k (k = 4..6).

Pure Python 3.9 (no numpy, uses bin(x).count('1')).
"""

import itertools
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple


def popcount(x: int) -> int:
    return bin(x).count("1")


def parity(x: int) -> int:
    return bin(x).count("1") & 1


def format_vec(a: int, k: int) -> str:
    return "".join(str((a >> i) & 1) for i in range(k))


def format_eq(a: int, b: int, k: int) -> str:
    terms = [f"x{i}" for i in range(k) if (a >> i) & 1]
    lhs = " + ".join(terms) if terms else "0"
    return f"{lhs} = {b}"


def format_clause(mask: int, val: int, k: int) -> str:
    """Clause falsified by (x & mask) == val."""
    lits = []
    for i in range(k):
        if (mask >> i) & 1:
            if (val >> i) & 1:
                lits.append(f"~x{i}")
            else:
                lits.append(f"x{i}")
    return "(" + " v ".join(lits) + ")" if lits else "FALSE"


# ---------------------------------------------------------------------------
# 1. Exact Affine Annihilator Ann(R) and Subspace Enumeration
# ---------------------------------------------------------------------------

def compute_annihilator(R_pts: Sequence[int], k: int) -> Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]:
    """
    Compute the exact affine annihilator:
      Ann(R) = { (a, b) in F_2^k x F_2 : forall x in R, <a, x> = b (mod 2) }.
    Returns (all_elements, basis) where basis has size d_ann = codim(aff(R)).
    """
    if not R_pts:
        raise ValueError("R must be non-empty")

    x0 = R_pts[0]
    diffs = [x ^ x0 for x in R_pts[1:]]

    # Exhaustive check over all a in F_2^k (exact and trivial for k <= 10)
    all_ann: List[Tuple[int, int]] = []
    for a in range(1 << k):
        ok = True
        for d in diffs:
            if parity(a & d) != 0:
                ok = False
                break
        if ok:
            b = parity(a & x0)
            all_ann.append((a, b))

    # Extract a linear basis of Ann(R) via GF(2) Gaussian elimination on `a`
    # (since (a, b) -> a is injective on Ann(R) for non-empty R)
    pivots: Dict[int, Tuple[int, int]] = {}
    basis: List[Tuple[int, int]] = []
    for a, b in all_ann:
        cur_a, cur_b = a, b
        for p in sorted(pivots.keys(), reverse=True):
            if (cur_a >> p) & 1:
                pa, pb = pivots[p]
                cur_a ^= pa
                cur_b ^= pb
        if cur_a != 0:
            msb = cur_a.bit_length() - 1
            pivots[msb] = (cur_a, cur_b)
            basis.append((a, b))

    assert len(all_ann) == (1 << len(basis)), (
        f"Annihilator size mismatch: {len(all_ann)} vs 2^{len(basis)}"
    )
    return all_ann, basis


def enumerate_r_subspaces(basis: Sequence[Tuple[int, int]], r: int) -> List[List[Tuple[int, int]]]:
    """
    Enumerate ALL r-dimensional linear subspaces W <= span(basis) via
    exact bijection with r x d RREF matrices over F_2.
    Returns a list of subspaces, each represented by its r basis elements (a, b).
    """
    d = len(basis)
    if r < 0 or r > d:
        return []
    if r == 0:
        return [[]]

    subspaces: List[List[Tuple[int, int]]] = []
    for pivot_cols in itertools.combinations(range(d), r):
        pivot_set = set(pivot_cols)
        # For each row i, free columns are those > pivot_cols[i] and not in pivot_set
        free_cols_per_row = [
            [c for c in range(pivot_cols[i] + 1, d) if c not in pivot_set]
            for i in range(r)
        ]
        # Total free bits across all rows
        row_choices = []
        for i in range(r):
            fcols = free_cols_per_row[i]
            choices_i = []
            for bits in range(1 << len(fcols)):
                a_sum, b_sum = basis[pivot_cols[i]]
                for idx, col in enumerate(fcols):
                    if (bits >> idx) & 1:
                        ca, cb = basis[col]
                        a_sum ^= ca
                        b_sum ^= cb
                choices_i.append((a_sum, b_sum))
            row_choices.append(choices_i)

        for W in itertools.product(*row_choices):
            subspaces.append(list(W))

    # Verify Gaussian binomial count
    num = 1
    den = 1
    for i in range(r):
        num *= (1 << (d - i)) - 1
        den *= (1 << (r - i)) - 1
    expected = num // den
    assert len(subspaces) == expected, f"Subspace count mismatch: {len(subspaces)} != {expected}"
    return subspaces


def subspace_mask(W: Sequence[Tuple[int, int]], k: int) -> int:
    """Bitmask of H_W = { x in {0,1}^k : forall (a,b) in W, <a,x> = b }."""
    mask = 0
    for x in range(1 << k):
        ok = True
        for a, b in W:
            if parity(a & x) != b:
                ok = False
                break
        if ok:
            mask |= (1 << x)
    return mask


# ---------------------------------------------------------------------------
# 2. Exact Prime Implicates of R
# ---------------------------------------------------------------------------

def compute_prime_implicates(R_mask: int, k: int) -> List[Tuple[int, int, int]]:
    """
    Compute ALL prime implicates of R subseteq {0,1}^k.
    Returns list of (clause_mask, clause_val, falsified_points_bitmask).
    """
    n = 1 << k
    full_mask = (1 << n) - 1
    var_pos = [0] * k
    var_neg = [0] * k
    for x in range(n):
        bit = 1 << x
        for i in range(k):
            if (x >> i) & 1:
                var_pos[i] |= bit
            else:
                var_neg[i] |= bit

    valid: Dict[Tuple[int, int], int] = {}

    def dfs(i: int, cmask: int, cval: int, subcube: int) -> None:
        if (subcube & R_mask) == 0:
            # Valid implicate! Any further specialization is non-prime, so we can
            # record this and still check if it's prime later — actually wait:
            # if (cmask, cval) is valid, NO extension of (cmask, cval) can be prime!
            # So we can prune immediately!
            valid[(cmask, cval)] = subcube
            return
        if i == k:
            return
        # 0: omit variable i
        dfs(i + 1, cmask, cval, subcube)
        # 1: x_i = 0 (literal x_i in clause)
        dfs(i + 1, cmask | (1 << i), cval, subcube & var_neg[i])
        # 2: x_i = 1 (literal ~x_i in clause)
        dfs(i + 1, cmask | (1 << i), cval | (1 << i), subcube & var_pos[i])

    dfs(0, 0, 0, full_mask)

    # Filter to true prime implicates (no proper sub-clause is valid)
    # Because we pruned extensions during DFS, `valid` may still contain a clause
    # whose sub-clause on an EARLIER variable was valid. Check every literal removal.
    def is_valid_subcube(cmask: int, cval: int) -> bool:
        sub = full_mask
        for i in range(k):
            if (cmask >> i) & 1:
                sub &= var_pos[i] if ((cval >> i) & 1) else var_neg[i]
        return (sub & R_mask) == 0

    primes: List[Tuple[int, int, int]] = []
    for (cmask, cval), subcube in valid.items():
        is_prime = True
        for i in range(k):
            if (cmask >> i) & 1:
                sub_m = cmask ^ (1 << i)
                sub_v = cval & ~(1 << i)
                if (sub_m, sub_v) in valid or is_valid_subcube(sub_m, sub_v):
                    is_prime = False
                    break
        if is_prime:
            primes.append((cmask, cval, subcube))

    return primes


# ---------------------------------------------------------------------------
# 3. Exact Minimum Set Cover (Branch-and-Bound with Exact Reductions)
# ---------------------------------------------------------------------------

def exact_min_set_cover(
    universe: int,
    candidates: Sequence[Tuple[int, int, int]],
) -> Tuple[int, List[Tuple[int, int]]]:
    """
    Exact minimum set cover of bitmask `universe` using `candidates`
    (each candidate is (cmask, cval, subcube_bitmask)).
    Returns (min_size, list_of_(cmask, cval)).
    """
    if universe == 0:
        return 0, []

    # Project candidates onto universe and deduplicate
    cov_to_clause: Dict[int, Tuple[int, int]] = {}
    for cmask, cval, sub in candidates:
        c = sub & universe
        if c != 0 and c not in cov_to_clause:
            cov_to_clause[c] = (cmask, cval)

    cands = list(cov_to_clause.keys())
    # Verify coverability
    union_all = 0
    for c in cands:
        union_all |= c
    assert (union_all & universe) == universe, "Universe is not coverable!"

    forced_clauses: List[Tuple[int, int]] = []

    def reduce_instance(U: int, C: List[int]) -> Tuple[int, List[int], List[int]]:
        """Exact reductions: subset dominance + essential (unique-cover) elements."""
        forced: List[int] = []
        while U != 0:
            # Project and deduplicate
            seen: Set[int] = set()
            proj: List[int] = []
            for c in C:
                p = c & U
                if p != 0 and p not in seen:
                    seen.add(p)
                    proj.append(p)
            # Remove dominated sets (c1 subset of c2)
            proj.sort(key=popcount, reverse=True)
            nondom: List[int] = []
            for c in proj:
                dominated = False
                for big in nondom:
                    if (c & big) == c:
                        dominated = True
                        break
                if not dominated:
                    nondom.append(c)
            C = nondom

            # Check for essential elements (covered by exactly 1 candidate)
            # Track elements covered once vs >= 2 times via bitmasks!
            once = 0
            twice = 0
            for c in C:
                twice |= (once & c)
                once |= c
            unique_elems = once & ~twice
            if unique_elems == 0:
                break

            # Any candidate covering a unique element is forced
            picked_union = 0
            for c in C:
                if c & unique_elems:
                    forced.append(c)
                    picked_union |= c
            U &= ~picked_union
        return U, C, forced

    # Map reduced bitmask back to original clause? Wait: during reductions `c & U`
    # changes the bitmask! Keep (cov_mask, original_clause) pairs instead.
    def reduce_pairs(
        U: int, pairs: List[Tuple[int, Tuple[int, int]]]
    ) -> Tuple[int, List[Tuple[int, Tuple[int, int]]], List[Tuple[int, int]]]:
        forced: List[Tuple[int, int]] = []
        while U != 0:
            by_cov: Dict[int, Tuple[int, int]] = {}
            for c, cl in pairs:
                p = c & U
                if p != 0 and p not in by_cov:
                    by_cov[p] = cl
            items = sorted(by_cov.items(), key=lambda kv: popcount(kv[0]), reverse=True)
            nondom: List[Tuple[int, Tuple[int, int]]] = []
            for c, cl in items:
                dominated = False
                for big, _ in nondom:
                    if (c & big) == c:
                        dominated = True
                        break
                if not dominated:
                    nondom.append((c, cl))
            pairs = nondom

            once = 0
            twice = 0
            for c, _ in pairs:
                twice |= (once & c)
                once |= c
            unique_elems = once & ~twice
            if unique_elems == 0:
                break

            picked_union = 0
            for c, cl in pairs:
                if c & unique_elems:
                    forced.append(cl)
                    picked_union |= c
            U &= ~picked_union
        return U, pairs, forced

    init_pairs = [(c, cl) for c, cl in cov_to_clause.items()]
    U0, pairs0, forced0 = reduce_pairs(universe, init_pairs)
    forced_clauses.extend(forced0)

    if U0 == 0:
        return len(forced_clauses), forced_clauses

    # Greedy upper bound
    def greedy_cover(U: int, pairs: List[Tuple[int, Tuple[int, int]]]) -> List[Tuple[int, int]]:
        rem = U
        sol: List[Tuple[int, int]] = []
        while rem != 0:
            best_c, best_cl = max(pairs, key=lambda kv: popcount(kv[0] & rem))
            sol.append(best_cl)
            rem &= ~best_c
        return sol

    best_sol = greedy_cover(U0, pairs0)
    best_len = len(best_sol)

    # Exact branch-and-bound
    def lower_bound(U: int, pairs: List[Tuple[int, Tuple[int, int]]]) -> int:
        # 1. Size-based lower bound
        max_sz = 0
        for c, _ in pairs:
            sz = popcount(c & U)
            if sz > max_sz:
                max_sz = sz
        if max_sz == 0:
            return 10**9
        u_cnt = popcount(U)
        lb1 = (u_cnt + max_sz - 1) // max_sz

        # 2. Disjoint-neighborhood element packing lower bound
        # Pick elements of U whose covering sets are pairwise disjoint
        lb2 = 0
        rem = U
        while rem != 0:
            lsb = rem & -rem
            lb2 += 1
            # Remove all elements that share a candidate with lsb
            nbhd = lsb
            for c, _ in pairs:
                if c & lsb:
                    nbhd |= c
            rem &= ~nbhd
        return lb1 if lb1 >= lb2 else lb2

    def bnb(U: int, pairs: List[Tuple[int, Tuple[int, int]]], cur: List[Tuple[int, int]]) -> None:
        nonlocal best_len, best_sol
        U, pairs, f = reduce_pairs(U, pairs)
        if f:
            cur = cur + f
        if len(cur) >= best_len:
            return
        if U == 0:
            best_len = len(cur)
            best_sol = list(cur)
            return

        lb = lower_bound(U, pairs)
        if len(cur) + lb >= best_len:
            return

        # Choose element u in U covered by the fewest candidates
        best_u = 0
        best_deg = 10**9
        tmp = U
        while tmp != 0:
            lsb = tmp & -tmp
            tmp ^= lsb
            deg = 0
            for c, _ in pairs:
                if c & lsb:
                    deg += 1
                    if deg >= best_deg:
                        break
            if deg < best_deg:
                best_deg = deg
                best_u = lsb
                if deg <= 2:
                    break

        # Branch on candidates covering best_u, largest coverage first
        branch_cands = [(c, cl) for c, cl in pairs if c & best_u]
        branch_cands.sort(key=lambda kv: popcount(kv[0] & U), reverse=True)
        for c, cl in branch_cands:
            if len(cur) + 1 >= best_len:
                break
            bnb(U & ~c, pairs, cur + [cl])

    bnb(U0, pairs0, [])
    total_sol = forced_clauses + best_sol
    return len(total_sol), total_sol


# ---------------------------------------------------------------------------
# 4. Exact kappa_r^conj(R) and kappa_r^lin(R)
# ---------------------------------------------------------------------------

def analyze_kappa_conj(name: str, R_pts: List[int], k: int, verbose_subspaces: bool = False) -> Dict:
    t0 = time.time()
    R_mask = 0
    for x in R_pts:
        R_mask |= (1 << x)

    all_ann, basis = compute_annihilator(R_pts, k)
    d_ann = len(basis)
    primes = compute_prime_implicates(R_mask, k)

    results_by_r = {}
    for r in range(d_ann + 1):
        subspaces = enumerate_r_subspaces(basis, r)
        best_val = 10**9
        best_W = None
        best_clauses = None
        all_W_results = []
        for W in subspaces:
            H_mask = subspace_mask(W, k)
            assert (H_mask & R_mask) == R_mask, "R not contained in H_W!"
            U = H_mask & ~R_mask
            val, clauses = exact_min_set_cover(U, primes)
            # Independent brute-force verification that H_W & Mod(clauses) == R
            check_mask = H_mask
            for cm, cv in clauses:
                for x in range(1 << k):
                    if (check_mask >> x) & 1:
                        if (x & cm) == cv:
                            check_mask &= ~(1 << x)
            assert check_mask == R_mask, f"Verification failed for {name}, r={r}, W={W}!"
            all_W_results.append((val, W, clauses))
            if val < best_val:
                best_val = val
                best_W = W
                best_clauses = clauses
        # Note: kappa_r^conj is min over codim <= r, which is non-increasing in r
        if r > 0 and results_by_r[r - 1]["kappa_conj"] < best_val:
            best_val = results_by_r[r - 1]["kappa_conj"]
        results_by_r[r] = {
            "kappa_conj": best_val,
            "num_subspaces": len(subspaces),
            "best_W": best_W,
            "best_clauses": best_clauses,
            "all_W_results": all_W_results,
        }

    dt = time.time() - t0
    print(f"=== {name} (k={k}, |R|={len(R_pts)}, d_ann={d_ann}, #primes={len(primes)}, {dt:.3f}s) ===")
    if d_ann > 0:
        print("  Ann(R) basis:", [format_eq(a, b, k) for a, b in basis])
    else:
        print("  Ann(R) = {0} (codim(aff(R)) = 0 -> kappa_r^conj is flat for all r!)")

    for r in range(d_ann + 1):
        info = results_by_r[r]
        W_str = ", ".join(format_eq(a, b, k) for a, b in info["best_W"]) if info["best_W"] else "none"
        vals = sorted(set(v for v, _, _ in info["all_W_results"]))
        print(
            f"  r={r} ({info['num_subspaces']} subspaces): "
            f"kappa_{r}^conj = {info['kappa_conj']}  "
            f"(distinct values across W: {vals})  "
            f"best W = [{W_str}]"
        )
        if verbose_subspaces and r > 0:
            for val, W, _ in sorted(info["all_W_results"], key=lambda t: t[0]):
                ws = ", ".join(format_eq(a, b, k) for a, b in W)
                print(f"      val={val:2d}  W=[{ws}]")
    print()
    return {
        "name": name,
        "k": k,
        "size_R": len(R_pts),
        "d_ann": d_ann,
        "num_primes": len(primes),
        "by_r": results_by_r,
    }


def analyze_kappa_lin(name: str, R_pts: List[int], k: int, max_r: int = 1) -> Dict:
    """
    Exact computation of kappa_r^lin(R):
    Minimum CNF size |Psi| over (x_0, ..., x_{k-1}, y_0, ..., y_{r-1}) where
    y_j = <a_j, x> (mod 2) are r auxiliary linear forms (over ALL choices of
    a_1, ..., a_r in F_2^k \\ {0}), such that
      R = { x in {0,1}^k : Psi(x, <a_1, x>, ..., <a_r, x>) = 1 }.

    Equivalently, in {0,1}^{k+r} with H_A = { (x, y) : y_j = <a_j, x> },
    R_tilde = { (x, <a_1,x>, ..., <a_r,x>) : x in R } subseteq H_A,
    find min CNF cover of H_A \\ R_tilde using clauses valid on R_tilde.
    """
    t0 = time.time()
    print(f"=== kappa_r^lin for {name} (k={k}, |R|={len(R_pts)}, max_r={max_r}) ===")
    results = {}

    # r = 0
    R_mask = 0
    for x in R_pts:
        R_mask |= (1 << x)
    primes0 = compute_prime_implicates(R_mask, k)
    U0 = ((1 << (1 << k)) - 1) & ~R_mask
    val0, cl0 = exact_min_set_cover(U0, primes0)
    results[0] = (val0, [], cl0)
    print(f"  r=0: kappa_0^lin = {val0}")

    # Non-trivial linear forms: weight >= 2 (weight-1 forms duplicate existing x_i)
    nontrivial_a = [a for a in range(1, 1 << k) if popcount(a) >= 2]

    for r in range(1, max_r + 1):
        best_val = results[r - 1][0]
        best_forms: List[int] = []
        best_clauses: List[Tuple[int, int]] = []
        all_form_vals: Dict[int, List[Tuple[int, ...]]] = {}
        k_ext = k + r

        for forms in itertools.combinations(nontrivial_a, r):
            # Build H_A and R_tilde in {0,1}^{k+r}
            H_mask = 0
            R_tilde_mask = 0
            R_set = set(R_pts)
            for x in range(1 << k):
                y = 0
                for j, a in enumerate(forms):
                    if parity(a & x):
                        y |= (1 << j)
                pt = x | (y << k)
                bit = 1 << pt
                H_mask |= bit
                if x in R_set:
                    R_tilde_mask |= bit
            U = H_mask & ~R_tilde_mask
            primes = compute_prime_implicates(R_tilde_mask, k_ext)
            val, clauses = exact_min_set_cover(U, primes)
            # Independent brute-force verification that {x : Psi(x, <a,x>) = 1} == R
            check_R = 0
            for x in range(1 << k):
                y = 0
                for j, a in enumerate(forms):
                    if parity(a & x):
                        y |= (1 << j)
                pt = x | (y << k)
                sat = True
                for cm, cv in clauses:
                    if (pt & cm) == cv:
                        sat = False
                        break
                if sat:
                    check_R |= (1 << x)
            assert check_R == R_mask, f"kappa_lin verification failed for {name}, forms={forms}!"
            all_form_vals.setdefault(val, []).append(forms)
            if val < best_val:
                best_val = val
                best_forms = list(forms)
                best_clauses = clauses

        results[r] = (best_val, best_forms, best_clauses)
        form_strs = [
            " + ".join(f"x{i}" for i in range(k) if (a >> i) & 1)
            for a in best_forms
        ]
        dist_str = ", ".join(f"{v}: {len(fs)} choices" for v, fs in sorted(all_form_vals.items()))
        total_tuples = sum(len(fs) for fs in all_form_vals.values())
        print(
            f"  r={r}: kappa_{r}^lin = {best_val}  "
            f"best forms = {form_strs}  "
            f"(distribution over {total_tuples} form tuples: {dist_str})"
        )
        if best_val in all_form_vals and len(all_form_vals[best_val]) <= 10:
            opt_list = [
                [" + ".join(f"x{i}" for i in range(k) if (a >> i) & 1) for a in fs]
                for fs in all_form_vals[best_val]
            ]
            print(f"       all optimal form tuples: {opt_list}")
        if best_clauses:
            cl_strs = []
            for cm, cv in best_clauses:
                lits = []
                for i in range(k_ext):
                    if (cm >> i) & 1:
                        vname = f"x{i}" if i < k else f"y{i-k}"
                        lits.append(f"~{vname}" if ((cv >> i) & 1) else vname)
                cl_strs.append("(" + " v ".join(lits) + ")")
            print(f"       witness clauses: {' & '.join(cl_strs)}")

    print(f"  (elapsed {time.time() - t0:.3f}s)\n")
    return results


# ---------------------------------------------------------------------------
# 5. Concrete Test Relations (R1) - (R5)
# ---------------------------------------------------------------------------

def rel_parity(k: int, b: int = 0) -> List[int]:
    return [x for x in range(1 << k) if parity(x) == b]


def rel_parity_product(d: int, m: int) -> List[int]:
    """Disjoint product of m copies of parity_d (= 0) on k = d * m variables."""
    k = d * m
    mask_block = (1 << d) - 1
    pts = []
    for x in range(1 << k):
        ok = True
        for j in range(m):
            if parity((x >> (j * d)) & mask_block) != 0:
                ok = False
                break
        if ok:
            pts.append(x)
    return pts


def rel_coupled_parity_clause_k5() -> List[int]:
    """
    k = 5: (x0 + x1 + x2 = 0) & (x3 + x4 = 0) & (x0 v x3)
    Two parity blocks (widths 3 and 2) coupled by 1 nonlinear clause.
    """
    pts = []
    for x in range(1 << 5):
        p1 = parity(x & 0b00111) == 0
        p2 = parity((x >> 3) & 0b11) == 0
        cl = ((x >> 0) & 1) or ((x >> 3) & 1)
        if p1 and p2 and cl:
            pts.append(x)
    return pts


def rel_coupled_parity_clause_k6() -> List[int]:
    """
    k = 6: (x0 + x1 + x2 = 0) & (x3 + x4 + x5 = 0) & (x0 v x3)
    Two parity-3 blocks coupled by 1 nonlinear clause.
    """
    pts = []
    for x in range(1 << 6):
        p1 = parity(x & 0b000111) == 0
        p2 = parity((x >> 3) & 0b000111) == 0
        cl = ((x >> 0) & 1) or ((x >> 3) & 1)
        if p1 and p2 and cl:
            pts.append(x)
    return pts


def rel_tseitin_k4_cut_k4() -> List[int]:
    """
    k = 4: Overlapping Tseitin-like cut constraints + 1 nonlinear clause:
      (x0 + x1 + x2 = 0) & (x2 + x3 = 0) & (x0 v x3)
    (2 vertices sharing edge x2; note x2+x3=0 is degree-2 vertex).
    Also check (x0 + x1 + x2 = 0) & (x1 + x2 + x3 = 0) & (x0 v x1).
    """
    pts = []
    for x in range(1 << 4):
        p1 = parity(x & 0b0111) == 0        # x0 + x1 + x2 = 0
        p2 = parity(x & 0b1100) == 0        # x2 + x3 = 0
        cl = ((x >> 0) & 1) or ((x >> 3) & 1)
        if p1 and p2 and cl:
            pts.append(x)
    return pts


def rel_tseitin_k4_2vertex_k5() -> List[int]:
    """
    k = 5: Two adjacent degree-3 vertices of K_4 sharing edge x2:
      v0: x0 + x1 + x2 = 0
      v1: x2 + x3 + x4 = 0
      plus 1 nonlinear clause (x0 v x3).
    """
    pts = []
    for x in range(1 << 5):
        p1 = parity(x & 0b00111) == 0       # x0 + x1 + x2 = 0
        p2 = parity(x & 0b11100) == 0       # x2 + x3 + x4 = 0
        cl = ((x >> 0) & 1) or ((x >> 3) & 1)
        if p1 and p2 and cl:
            pts.append(x)
    return pts


def rel_tseitin_k4_diamond_k5() -> List[int]:
    """
    k = 5: Tseitin on K_4 - e (diamond graph, 4 vertices, 5 edges) + 1 nonlinear clause:
      edges: x0=(0,1), x1=(1,2), x2=(2,3), x3=(3,0), x4=(0,2)
      v0: x0 + x3 + x4 = 0
      v1: x0 + x1 = 0
      v2: x1 + x2 + x4 = 0
      (v3: x2 + x3 = 0 is implied!)
      plus 1 nonlinear clause (x0 v x2).
    """
    pts = []
    for x in range(1 << 5):
        v0 = parity(x & 0b11001) == 0  # x0 + x3 + x4 = 0
        v1 = parity(x & 0b00011) == 0  # x0 + x1 = 0
        v2 = parity(x & 0b10110) == 0  # x1 + x2 + x4 = 0
        cl = ((x >> 0) & 1) or ((x >> 2) & 1)
        if v0 and v1 and v2 and cl:
            pts.append(x)
    return pts


def rel_tseitin_k4_pure_k6() -> List[int]:
    """
    k = 6: Pure Tseitin on K_4 (NO nonlinear clause):
      v0: x0 + x1 + x2 = 0
      v1: x0 + x3 + x4 = 0
      v2: x1 + x3 + x5 = 0
    """
    pts = []
    for x in range(1 << 6):
        v0 = parity(x & 0b000111) == 0
        v1 = parity(x & 0b011001) == 0
        v2 = parity(x & 0b101010) == 0
        if v0 and v1 and v2:
            pts.append(x)
    return pts


def rel_tseitin_k4_full_k6() -> List[int]:
    """
    k = 6: Full Tseitin on K_4 (4 vertices, 6 edges) + 1 nonlinear clause:
      edges: x0=(0,1), x1=(0,2), x2=(0,3), x3=(1,2), x4=(1,3), x5=(2,3)
      v0: x0 + x1 + x2 = 0
      v1: x0 + x3 + x4 = 0
      v2: x1 + x3 + x5 = 0
      (v3: x2 + x4 + x5 = 0 is implied!)
      plus 1 nonlinear clause (x0 v x5).
    """
    pts = []
    for x in range(1 << 6):
        v0 = parity(x & 0b000111) == 0  # x0 + x1 + x2 = 0
        v1 = parity(x & 0b011001) == 0  # x0 + x3 + x4 = 0
        v2 = parity(x & 0b101010) == 0  # x1 + x3 + x5 = 0
        cl = ((x >> 0) & 1) or ((x >> 5) & 1)
        if v0 and v1 and v2 and cl:
            pts.append(x)
    return pts


def rel_or2_o_xor2() -> List[int]:
    """k = 4: OR_2(x0 + x1, x2 + x3) = 1."""
    pts = []
    for x in range(1 << 4):
        p0 = parity(x & 0b0011)
        p1 = parity((x >> 2) & 0b0011)
        if p0 or p1:
            pts.append(x)
    return pts


def rel_maj3_o_xor2() -> List[int]:
    """k = 6: Maj_3(x0 + x1, x2 + x3, x4 + x5) = 1."""
    pts = []
    for x in range(1 << 6):
        p0 = parity(x & 0b000011)
        p1 = parity((x >> 2) & 0b000011)
        p2 = parity((x >> 4) & 0b000011)
        if (p0 + p1 + p2) >= 2:
            pts.append(x)
    return pts


def main() -> None:
    print("======================================================================")
    print("EXACT COMPUTATION OF kappa_r^conj(R) AND kappa_r^lin(R)")
    print("======================================================================\n")

    # (R1) Single parity
    analyze_kappa_conj("(R1a) Single parity XOR_4", rel_parity(4), 4)
    analyze_kappa_conj("(R1b) Single parity XOR_5", rel_parity(5), 5)

    # (R2) Disjoint product of parities (CRITICAL TEST: verbose over all subspaces!)
    analyze_kappa_conj("(R2a) Product XOR_2 x XOR_2", rel_parity_product(2, 2), 4, verbose_subspaces=True)
    analyze_kappa_conj("(R2b) Product XOR_3 x XOR_3", rel_parity_product(3, 2), 6, verbose_subspaces=True)
    analyze_kappa_conj("(R2c) Product XOR_2 x XOR_2 x XOR_2", rel_parity_product(2, 3), 6, verbose_subspaces=True)

    # (R3) Coupled Parity + Nonlinear Clause
    analyze_kappa_conj("(R3a) Coupled (XOR_3 & XOR_2 & (x0 v x3))", rel_coupled_parity_clause_k5(), 5, verbose_subspaces=True)
    analyze_kappa_conj("(R3b) Coupled (XOR_3 & XOR_3 & (x0 v x3))", rel_coupled_parity_clause_k6(), 6, verbose_subspaces=True)

    # (R4) Tseitin cut on K_4 + 1 nonlinear clause
    analyze_kappa_conj("(R4a) Tseitin 2-cut (k=4): (x0+x1+x2=0)&(x2+x3=0)&(x0 v x3)", rel_tseitin_k4_cut_k4(), 4, verbose_subspaces=True)
    analyze_kappa_conj("(R4b) Tseitin K_4 2-vertex cut (k=5): (x0+x1+x2=0)&(x2+x3+x4=0)&(x0 v x3)", rel_tseitin_k4_2vertex_k5(), 5, verbose_subspaces=True)
    analyze_kappa_conj("(R4c) Tseitin K_4-e diamond (k=5) + (x0 v x2)", rel_tseitin_k4_diamond_k5(), 5, verbose_subspaces=True)
    analyze_kappa_conj("(R4d-pure) Pure Tseitin K_4 (k=6, no nonlinear clause)", rel_tseitin_k4_pure_k6(), 6, verbose_subspaces=True)
    r4d = analyze_kappa_conj("(R4d) Full Tseitin K_4 (k=6) + (x0 v x5)", rel_tseitin_k4_full_k6(), 6, verbose_subspaces=True)
    print("  [R4d r=1 optimal non-vertex cut witness clauses]:")
    best_cl_r4d = r4d["by_r"][1]["best_clauses"]
    print("   ", " & ".join(format_clause(m, v, 6) for m, v in best_cl_r4d))
    print()

    # (R5) Parity-Lifted Nonlinear
    analyze_kappa_conj("(R5a) OR_2 o XOR_2", rel_or2_o_xor2(), 4)
    analyze_kappa_conj("(R5b) Maj_3 o XOR_2", rel_maj3_o_xor2(), 6)

    # Exact kappa_r^lin on OR_2 o XOR_2 (r = 0, 1, 2) and Maj_3 o XOR_2 (r = 0, 1)
    analyze_kappa_lin("(R5a) OR_2 o XOR_2", rel_or2_o_xor2(), 4, max_r=2)
    analyze_kappa_lin("(R5b) Maj_3 o XOR_2", rel_maj3_o_xor2(), 6, max_r=1)

    # Specifically compare block-aligned y0 = x0+x1 vs non-block-aligned y0 = x0+x1+x2+x3 on Maj_3 o XOR_2
    R_maj = rel_maj3_o_xor2()
    R_maj_set = set(R_maj)
    for label, a in [("block-aligned y0=x0+x1", 0b000011), ("non-block-aligned y0=x0+x1+x2+x3", 0b001111)]:
        H_m = 0
        Rt_m = 0
        for x in range(1 << 6):
            pt = x | (parity(a & x) << 6)
            H_m |= (1 << pt)
            if x in R_maj_set:
                Rt_m |= (1 << pt)
        ps = compute_prime_implicates(Rt_m, 7)
        v, _ = exact_min_set_cover(H_m & ~Rt_m, ps)
        print(f"  [Maj_3 o XOR_2 r=1 check] {label}: exact min CNF = {v}")


if __name__ == "__main__":
    main()
