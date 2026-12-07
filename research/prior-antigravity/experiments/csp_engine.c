/*
 * Stage 1 Cross-Algorithm CSP Laboratory Engine (Pure C, zero external deps)
 * Implements:
 *   1. Exact CDCL SAT solver (1-UIP learning, VSIDS, Luby restarts, random phase)
 *   2. WalkSAT (SKC noise heuristic)
 *   3. Blind F2-XOR block detector + bitpacked Gaussian elimination (delta_alg)
 *   4. Point-to-set freezing susceptibility (chi_PTS at radius r)
 *   5. Multi-start solution sampler & overlap-gap extractor (Delta_OGP)
 *
 * Protocol (stdin -> stdout):
 *   Reads a single DIMACS-like task:
 *     n m seed mode [planted_bits...]
 *     followed by m clauses: k lit_1 ... lit_k  (1-indexed signed ints)
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define MAX_VARS 256
#define MAX_ORIG_CLAUSES 4096
#define MAX_CLAUSES 32768
#define MAX_CL_LEN 256

/* Fast xorshift64* PRNG */
static uint64_t rng_state = 1;
static inline uint64_t rng_next(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 2685821657736338717ULL;
}
static inline uint32_t rng_int(uint32_t bound) {
    return (uint32_t)(rng_next() % bound);
}
static inline double rng_double(void) {
    return (double)(rng_next() >> 11) * (1.0 / 9007199254740992.0);
}

/* Literal encoding: var in [0, n-1], sign 0 = positive, 1 = negative.
 * lit = (var << 1) | sign. Negation = lit ^ 1. */
static inline int lit_var(int l) { return l >> 1; }
static inline int lit_sign(int l) { return l & 1; }
static inline int lit_neg(int l) { return l ^ 1; }
static inline int mk_lit(int v, int s) { return (v << 1) | s; }

typedef struct {
    int len;
    int *lits;
} Clause;

typedef struct {
    int n;
    int orig_m;
    int m;
    Clause clauses[MAX_CLAUSES];
    int *pool;
    int pool_pos;
    int pool_cap;

    /* Watch lists: watch[lit] is dynamic array of clause indices */
    int *watches[2 * MAX_VARS];
    int w_len[2 * MAX_VARS];
    int w_cap[2 * MAX_VARS];

    /* Assignment state: -1 unassigned, 0 false, 1 true */
    int8_t val[MAX_VARS];
    int level[MAX_VARS];
    int reason[MAX_VARS]; /* clause index, -1 if decision */
    int trail[MAX_VARS];
    int trail_len;
    int trail_lim[MAX_VARS];
    int dlevel;
    int qhead;

    /* VSIDS */
    double activity[MAX_VARS];
    double var_inc;
    int8_t saved_phase[MAX_VARS];

    /* Stats */
    int64_t decisions;
    int64_t conflicts;
    int64_t learned_count;
    int64_t learned_width_sum;
    int max_learned_width;
    int random_phase;
    int64_t conflict_limit;
} Solver;

static Solver S;

static void watch_push(int lit, int cid) {
    if (S.w_len[lit] == S.w_cap[lit]) {
        int ncap = S.w_cap[lit] ? S.w_cap[lit] * 2 : 16;
        S.watches[lit] = (int *)realloc(S.watches[lit], (size_t)ncap * sizeof(int));
        S.w_cap[lit] = ncap;
    }
    S.watches[lit][S.w_len[lit]++] = cid;
}

static inline int lit_val(int lit) {
    int8_t v = S.val[lit_var(lit)];
    if (v < 0) return -1;
    return v ^ lit_sign(lit);
}

static void solver_reset_base(int n, int m, int *cl_lens, int **cl_lits) {
    S.n = n;
    S.orig_m = 0;
    S.m = 0;
    if (!S.pool) {
        S.pool_cap = 1 << 20;
        S.pool = (int *)malloc((size_t)S.pool_cap * sizeof(int));
    }
    S.pool_pos = 0;
    for (int i = 0; i < 2 * n; i++) {
        S.w_len[i] = 0;
    }
    for (int v = 0; v < n; v++) {
        S.val[v] = -1;
        S.level[v] = 0;
        S.reason[v] = -1;
        S.activity[v] = 0.0;
        S.saved_phase[v] = 0;
    }
    S.trail_len = 0;
    S.dlevel = 0;
    S.qhead = 0;
    S.var_inc = 1.0;
    S.decisions = 0;
    S.conflicts = 0;
    S.learned_count = 0;
    S.learned_width_sum = 0;
    S.max_learned_width = 0;
    S.random_phase = 0;
    S.conflict_limit = 500000;

    for (int i = 0; i < m; i++) {
        int len = cl_lens[i];
        if (S.pool_pos + len + 4 >= S.pool_cap) {
            S.pool_cap *= 2;
            S.pool = (int *)realloc(S.pool, (size_t)S.pool_cap * sizeof(int));
        }
        int cid = S.m++;
        S.clauses[cid].len = len;
        S.clauses[cid].lits = S.pool + S.pool_pos;
        memcpy(S.clauses[cid].lits, cl_lits[i], (size_t)len * sizeof(int));
        S.pool_pos += len;
        if (len >= 2) {
            watch_push(S.clauses[cid].lits[0], cid);
            watch_push(S.clauses[cid].lits[1], cid);
        }
        for (int j = 0; j < len; j++) {
            S.activity[lit_var(cl_lits[i][j])] += 1.0;
        }
    }
    S.orig_m = S.m;
}

static void enqueue(int lit, int reason_cid) {
    int v = lit_var(lit);
    S.val[v] = (int8_t)(1 ^ lit_sign(lit));
    S.level[v] = S.dlevel;
    S.reason[v] = reason_cid;
    S.saved_phase[v] = S.val[v];
    S.trail[S.trail_len++] = lit;
}

static void backtrack(int target_level) {
    if (S.dlevel <= target_level) return;
    int lim = S.trail_lim[target_level];
    for (int i = S.trail_len - 1; i >= lim; i--) {
        int v = lit_var(S.trail[i]);
        S.val[v] = -1;
        S.reason[v] = -1;
    }
    S.trail_len = lim;
    S.qhead = lim;
    S.dlevel = target_level;
}

/* Returns conflicting clause index, or -1 if no conflict */
static int propagate(void) {
    while (S.qhead < S.trail_len) {
        int p = S.trail[S.qhead++];
        int false_lit = lit_neg(p);
        int *ws = S.watches[false_lit];
        int wlen = S.w_len[false_lit];
        int i = 0, j = 0;
        while (i < wlen) {
            int cid = ws[i++];
            Clause *c = &S.clauses[cid];
            int *lits = c->lits;
            if (lits[0] == false_lit) {
                lits[0] = lits[1];
                lits[1] = false_lit;
            }
            int first = lits[0];
            if (lit_val(first) == 1) {
                ws[j++] = cid;
                continue;
            }
            int found = 0;
            for (int k = 2; k < c->len; k++) {
                if (lit_val(lits[k]) != 0) {
                    lits[1] = lits[k];
                    lits[k] = false_lit;
                    watch_push(lits[1], cid);
                    found = 1;
                    break;
                }
            }
            if (found) continue;
            ws[j++] = cid;
            if (lit_val(first) == 0) {
                while (i < wlen) ws[j++] = ws[i++];
                S.w_len[false_lit] = j;
                S.qhead = S.trail_len;
                return cid;
            } else {
                enqueue(first, cid);
            }
        }
        S.w_len[false_lit] = j;
    }
    return -1;
}

static void bump_var(int v) {
    S.activity[v] += S.var_inc;
    if (S.activity[v] > 1e100) {
        for (int i = 0; i < S.n; i++) S.activity[i] *= 1e-100;
        S.var_inc *= 1e-100;
    }
}

static int luby(int i) {
    int size = 1, seq = 0;
    while (size < i + 1) { seq++; size = 2 * size + 1; }
    while (size - 1 != i) {
        size = (size - 1) >> 1;
        seq--;
        i = i % size;
    }
    return 1 << seq;
}

static int analyze_and_learn(int confl_cid, int *out_bt_level, int *out_uip_lit) {
    static uint8_t seen[MAX_VARS];
    static int learnt[MAX_CL_LEN];
    memset(seen, 0, (size_t)S.n);
    int learnt_len = 1; /* slot 0 reserved for UIP */
    int pathC = 0;
    int p = -1;
    int idx = S.trail_len - 1;
    int cid = confl_cid;

    do {
        Clause *c = &S.clauses[cid];
        for (int j = (p == -1 ? 0 : 1); j < c->len; j++) {
            int q = c->lits[j];
            int v = lit_var(q);
            if (!seen[v] && S.level[v] > 0) {
                bump_var(v);
                seen[v] = 1;
                if (S.level[v] == S.dlevel) {
                    pathC++;
                } else {
                    learnt[learnt_len++] = q;
                }
            }
        }
        while (!seen[lit_var(S.trail[idx])]) idx--;
        p = S.trail[idx--];
        cid = S.reason[lit_var(p)];
        seen[lit_var(p)] = 0;
        pathC--;
    } while (pathC > 0);

    learnt[0] = lit_neg(p);
    *out_uip_lit = learnt[0];

    int bt_level = 0;
    if (learnt_len > 1) {
        int max_i = 1;
        for (int i = 2; i < learnt_len; i++) {
            if (S.level[lit_var(learnt[i])] > S.level[lit_var(learnt[max_i])]) {
                max_i = i;
            }
        }
        int tmp = learnt[1];
        learnt[1] = learnt[max_i];
        learnt[max_i] = tmp;
        bt_level = S.level[lit_var(learnt[1])];
    }
    *out_bt_level = bt_level;

    S.learned_count++;
    S.learned_width_sum += learnt_len;
    if (learnt_len > S.max_learned_width) S.max_learned_width = learnt_len;

    if (learnt_len == 1) {
        return -1;
    }
    if (S.m >= MAX_CLAUSES - 1) {
        return -1;
    }
    if (S.pool_pos + learnt_len + 4 >= S.pool_cap) {
        S.pool_cap *= 2;
        S.pool = (int *)realloc(S.pool, (size_t)S.pool_cap * sizeof(int));
        /* Fix up pointers not needed if we re-index, so keep pool big enough:
         * Instead allocate per-clause or pre-reserve 16MB pool once. */
    }
    int ncid = S.m++;
    S.clauses[ncid].len = learnt_len;
    S.clauses[ncid].lits = S.pool + S.pool_pos;
    memcpy(S.clauses[ncid].lits, learnt, (size_t)learnt_len * sizeof(int));
    S.pool_pos += learnt_len;
    watch_push(learnt[0], ncid);
    watch_push(learnt[1], ncid);
    return ncid;
}

/* Returns 1 = SAT, 0 = UNSAT, -1 = LIMIT */
static int cdcl_solve(const int *assumps, int n_assumps) {
    /* First enqueue unit clauses from original CNF */
    for (int i = 0; i < S.orig_m; i++) {
        if (S.clauses[i].len == 0) return 0;
        if (S.clauses[i].len == 1) {
            int l = S.clauses[i].lits[0];
            int lv = lit_val(l);
            if (lv == 0) return 0;
            if (lv < 0) enqueue(l, -1);
        }
    }
    for (int i = 0; i < n_assumps; i++) {
        int l = assumps[i];
        int lv = lit_val(l);
        if (lv == 0) return 0;
        if (lv < 0) enqueue(l, -1);
    }
    if (propagate() != -1) return 0;

    int restart_idx = 0;
    int64_t next_restart = 64;

    while (1) {
        int confl = propagate();
        if (confl != -1) {
            S.conflicts++;
            if (S.conflicts >= S.conflict_limit) return -1;
            if (S.dlevel == 0) return 0;
            int bt_level = 0, uip_lit = 0;
            int ncid = analyze_and_learn(confl, &bt_level, &uip_lit);
            backtrack(bt_level);
            enqueue(uip_lit, ncid);
            S.var_inc *= (1.0 / 0.95);
            if (S.conflicts >= next_restart) {
                restart_idx++;
                next_restart = S.conflicts + 64 * luby(restart_idx);
                backtrack(0);
            }
        } else {
            /* Pick unassigned variable with highest activity (random tie-break) */
            int best_v = -1;
            double best_act = -1.0;
            for (int v = 0; v < S.n; v++) {
                if (S.val[v] < 0) {
                    double a = S.activity[v];
                    if (S.random_phase) a += 1e-6 * rng_double();
                    if (best_v < 0 || a > best_act) {
                        best_act = a;
                        best_v = v;
                    }
                }
            }
            if (best_v < 0) return 1; /* SAT */
            S.decisions++;
            S.trail_lim[S.dlevel++] = S.trail_len;
            int phase = S.random_phase ? (int)(rng_next() & 1) : S.saved_phase[best_v];
            enqueue(mk_lit(best_v, 1 ^ phase), -1);
        }
    }
}

/* WalkSAT (SKC heuristic, noise = 0.50). Returns flips if SAT, or -1 if failed within max_flips. */
static int64_t run_walksat(int n, int m, int *cl_lens, int **cl_lits, int64_t max_flips, int8_t *out_assign) {
    static int8_t a[MAX_VARS];
    static int sat_cnt[MAX_ORIG_CLAUSES];
    static int unsat_list[MAX_ORIG_CLAUSES];
    static int unsat_pos[MAX_ORIG_CLAUSES];
    static int occ_pos_len[MAX_VARS], occ_neg_len[MAX_VARS];
    static int occ_pos[MAX_VARS][128], occ_neg[MAX_VARS][128];

    for (int v = 0; v < n; v++) { occ_pos_len[v] = 0; occ_neg_len[v] = 0; }
    for (int c = 0; c < m; c++) {
        for (int j = 0; j < cl_lens[c]; j++) {
            int l = cl_lits[c][j];
            int v = lit_var(l);
            if (lit_sign(l) == 0) {
                if (occ_pos_len[v] < 128) occ_pos[v][occ_pos_len[v]++] = c;
            } else {
                if (occ_neg_len[v] < 128) occ_neg[v][occ_neg_len[v]++] = c;
            }
        }
    }

    int64_t total_flips = 0;
    int64_t restart_interval = 20000;
    while (total_flips < max_flips) {
        int unsat_n = 0;
        for (int v = 0; v < n; v++) a[v] = (int8_t)(rng_next() & 1);
        for (int c = 0; c < m; c++) {
            int sc = 0;
            for (int j = 0; j < cl_lens[c]; j++) {
                int l = cl_lits[c][j];
                if ((a[lit_var(l)] ^ lit_sign(l)) == 1) sc++;
            }
            sat_cnt[c] = sc;
            if (sc == 0) {
                unsat_pos[c] = unsat_n;
                unsat_list[unsat_n++] = c;
            } else {
                unsat_pos[c] = -1;
            }
        }
        int64_t limit = total_flips + restart_interval;
        if (limit > max_flips) limit = max_flips;
        while (total_flips < limit) {
            if (unsat_n == 0) {
                if (out_assign) memcpy(out_assign, a, (size_t)n);
                return total_flips;
            }
            int c = unsat_list[rng_int((uint32_t)unsat_n)];
            int clen = cl_lens[c];
            if (clen == 0) return -1;
            int best_v = -1, best_brk = 1000000;
            int zero_vs[MAX_CL_LEN], n_zero = 0;
            for (int j = 0; j < clen; j++) {
                int v = lit_var(cl_lits[c][j]);
                /* Break count = clauses currently having sat_cnt == 1 where v is true */
                int brk = 0;
                int *occs = a[v] ? occ_pos[v] : occ_neg[v];
                int olen = a[v] ? occ_pos_len[v] : occ_neg_len[v];
                for (int k = 0; k < olen; k++) {
                    if (sat_cnt[occs[k]] == 1) brk++;
                }
                if (brk == 0) zero_vs[n_zero++] = v;
                if (brk < best_brk) { best_brk = brk; best_v = v; }
            }
            int flip_v;
            if (n_zero > 0) {
                flip_v = zero_vs[rng_int((uint32_t)n_zero)];
            } else if (rng_double() < 0.50) {
                flip_v = lit_var(cl_lits[c][rng_int((uint32_t)clen)]);
            } else {
                flip_v = best_v;
            }
            /* Flip flip_v and update sat_cnt / unsat_list */
            int *true_before = a[flip_v] ? occ_pos[flip_v] : occ_neg[flip_v];
            int tb_len = a[flip_v] ? occ_pos_len[flip_v] : occ_neg_len[flip_v];
            int *false_before = a[flip_v] ? occ_neg[flip_v] : occ_pos[flip_v];
            int fb_len = a[flip_v] ? occ_neg_len[flip_v] : occ_pos_len[flip_v];
            a[flip_v] ^= 1;
            for (int k = 0; k < tb_len; k++) {
                int ci = true_before[k];
                if (--sat_cnt[ci] == 0) {
                    unsat_pos[ci] = unsat_n;
                    unsat_list[unsat_n++] = ci;
                }
            }
            for (int k = 0; k < fb_len; k++) {
                int ci = false_before[k];
                if (++sat_cnt[ci] == 1) {
                    int pos = unsat_pos[ci];
                    int last_c = unsat_list[--unsat_n];
                    unsat_list[pos] = last_c;
                    unsat_pos[last_c] = pos;
                    unsat_pos[ci] = -1;
                }
            }
            total_flips++;
        }
    }
    return -1;
}

/* Blind F2-XOR block detector + bitpacked Gaussian elimination.
 * Detects complete k-XOR blocks (k <= 4: 2^(k-1) clauses on same sorted variable tuple
 * with identical parity of negated literals).
 * Computes:
 *   delta_alg = 1 - (clauses covered by complete XOR blocks) / m
 *   gauss_sat: 1 if detected XOR system is consistent, 0 if inconsistent
 *   gauss_ops: row XOR operations performed
 */
typedef struct {
    int k;
    int vars[4];
    int parity; /* rhs of XOR: sum x_i = parity (mod 2) */
} XorEq;

static void analyze_f2_algebraic(int n, int m, int *cl_lens, int **cl_lits,
                                 double *out_delta_alg, int *out_n_xors,
                                 int *out_gauss_sat, int64_t *out_gauss_ops) {
    static uint8_t covered[MAX_ORIG_CLAUSES];
    static XorEq eqs[MAX_ORIG_CLAUSES];
    memset(covered, 0, (size_t)m);
    int n_xors = 0;

    /* For each clause of length k in [1..4], sort its vars and sign mask */
    static int svars[MAX_ORIG_CLAUSES][4];
    static int smask[MAX_ORIG_CLAUSES];
    for (int c = 0; c < m; c++) {
        int len = cl_lens[c];
        if (len >= 1 && len <= 4) {
            int vs[4], sg[4];
            for (int j = 0; j < len; j++) {
                vs[j] = lit_var(cl_lits[c][j]);
                sg[j] = lit_sign(cl_lits[c][j]);
            }
            /* Insertion sort by var */
            for (int a = 1; a < len; a++) {
                int tv = vs[a], ts = sg[a], b = a - 1;
                while (b >= 0 && vs[b] > tv) {
                    vs[b + 1] = vs[b]; sg[b + 1] = sg[b]; b--;
                }
                vs[b + 1] = tv; sg[b + 1] = ts;
            }
            int mask = 0;
            for (int j = 0; j < len; j++) {
                svars[c][j] = vs[j];
                if (sg[j]) mask |= (1 << j);
            }
            smask[c] = mask;
        }
    }

    static uint8_t visited_group[MAX_ORIG_CLAUSES];
    memset(visited_group, 0, (size_t)m);
    for (int c = 0; c < m; c++) {
        if (visited_group[c]) continue;
        int len = cl_lens[c];
        if (len < 1 || len > 4) continue;
        /* Collect all clauses with identical sorted variable tuple */
        int members[16], nmem = 0;
        uint16_t even_seen = 0, odd_seen = 0;
        for (int c2 = c; c2 < m; c2++) {
            if (cl_lens[c2] != len) continue;
            int eq = 1;
            for (int j = 0; j < len; j++) {
                if (svars[c2][j] != svars[c][j]) { eq = 0; break; }
            }
            if (eq) {
                visited_group[c2] = 1;
                if (nmem < 16) members[nmem++] = c2;
                int pm = smask[c2];
                int pop = __builtin_popcount((unsigned)pm);
                if ((pop & 1) == 0) even_seen |= (uint16_t)(1u << pm);
                else odd_seen |= (uint16_t)(1u << pm);
            }
        }
        int need = 1 << (len - 1);
        int even_cnt = __builtin_popcount((unsigned)even_seen);
        int odd_cnt = __builtin_popcount((unsigned)odd_seen);
        if (even_cnt == need || odd_cnt == need) {
            /* A clause forbids assignments matching its inverted signs;
             * if all even-sign-count clauses are present, every assignment with
             * even # of 1s is forbidden => sum x_i = 1 (mod 2). */
            if (even_cnt == need) {
                for (int i = 0; i < nmem; i++) {
                    if ((__builtin_popcount((unsigned)smask[members[i]]) & 1) == 0)
                        covered[members[i]] = 1;
                }
                XorEq *e = &eqs[n_xors++];
                e->k = len;
                for (int j = 0; j < len; j++) e->vars[j] = svars[c][j];
                e->parity = 1;
            }
            if (odd_cnt == need) {
                for (int i = 0; i < nmem; i++) {
                    if ((__builtin_popcount((unsigned)smask[members[i]]) & 1) == 1)
                        covered[members[i]] = 1;
                }
                XorEq *e = &eqs[n_xors++];
                e->k = len;
                for (int j = 0; j < len; j++) e->vars[j] = svars[c][j];
                e->parity = 0;
            }
        }
    }

    int cov_cnt = 0;
    for (int c = 0; c < m; c++) if (covered[c]) cov_cnt++;
    *out_delta_alg = (m > 0) ? (1.0 - (double)cov_cnt / (double)m) : 1.0;
    *out_n_xors = n_xors;

    /* Bitpacked F2 Gaussian elimination (supports up to 256 vars: 4 x uint64_t + rhs) */
    static uint64_t rows[MAX_ORIG_CLAUSES][5];
    for (int r = 0; r < n_xors; r++) {
        rows[r][0] = rows[r][1] = rows[r][2] = rows[r][3] = rows[r][4] = 0;
        for (int j = 0; j < eqs[r].k; j++) {
            int v = eqs[r].vars[j];
            rows[r][v >> 6] |= (1ULL << (v & 63));
        }
        rows[r][4] = (uint64_t)eqs[r].parity;
    }

    int64_t ops = 0;
    int pivot_row = 0;
    for (int col = 0; col < n && pivot_row < n_xors; col++) {
        int w = col >> 6;
        uint64_t bit = 1ULL << (col & 63);
        int sel = -1;
        for (int r = pivot_row; r < n_xors; r++) {
            if (rows[r][w] & bit) { sel = r; break; }
        }
        if (sel < 0) continue;
        if (sel != pivot_row) {
            for (int k = 0; k < 5; k++) {
                uint64_t tmp = rows[pivot_row][k];
                rows[pivot_row][k] = rows[sel][k];
                rows[sel][k] = tmp;
            }
        }
        for (int r = 0; r < n_xors; r++) {
            if (r != pivot_row && (rows[r][w] & bit)) {
                for (int k = 0; k < 5; k++) rows[r][k] ^= rows[pivot_row][k];
                ops++;
            }
        }
        pivot_row++;
    }
    int consistent = 1;
    for (int r = pivot_row; r < n_xors; r++) {
        if ((rows[r][0] | rows[r][1] | rows[r][2] | rows[r][3]) == 0 && rows[r][4] != 0) {
            consistent = 0;
            break;
        }
    }
    *out_gauss_sat = consistent;
    *out_gauss_ops = ops;
}

/* Compute exact point-to-set freezing susceptibility chi_PTS(radius) around planted assignment x*.
 * Uses BFS on primal variable-cooccurrence graph. */
static double compute_chi_pts(int n, int m, int *cl_lens, int **cl_lits,
                              const int8_t *planted, int radius) {
    static uint8_t adj[MAX_VARS][MAX_VARS];
    for (int i = 0; i < n; i++) memset(adj[i], 0, (size_t)n);
    for (int c = 0; c < m; c++) {
        for (int a = 0; a < cl_lens[c]; a++) {
            int va = lit_var(cl_lits[c][a]);
            for (int b = a + 1; b < cl_lens[c]; b++) {
                int vb = lit_var(cl_lits[c][b]);
                adj[va][vb] = 1;
                adj[vb][va] = 1;
            }
        }
    }

    int frozen = 0;
    int dist[MAX_VARS], q[MAX_VARS], assumps[MAX_VARS];
    for (int root = 0; root < n; root++) {
        for (int i = 0; i < n; i++) dist[i] = 999;
        int qh = 0, qt = 0;
        dist[root] = 0;
        q[qt++] = root;
        while (qh < qt) {
            int u = q[qh++];
            if (dist[u] >= radius) continue;
            for (int v = 0; v < n; v++) {
                if (adj[u][v] && dist[v] > dist[u] + 1) {
                    dist[v] = dist[u] + 1;
                    q[qt++] = v;
                }
            }
        }
        int na = 0;
        /* Flip root away from planted[root], pin all variables at dist > radius to planted */
        assumps[na++] = mk_lit(root, planted[root]); /* sign=1 if planted=1 => ~root; sign=0 if planted=0 => +root */
        for (int v = 0; v < n; v++) {
            if (dist[v] > radius) {
                assumps[na++] = mk_lit(v, 1 ^ planted[v]);
            }
        }
        solver_reset_base(n, m, cl_lens, cl_lits);
        S.conflict_limit = 50000;
        int res = cdcl_solve(assumps, na);
        if (res == 0) frozen++;
    }
    return (double)frozen / (double)n;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da < db) ? -1 : (da > db ? 1 : 0);
}

/* Multi-start solution sampler to estimate overlap gap width Delta_OGP.
 * Samples up to 24 solutions using randomized-phase CDCL + WalkSAT starts + planted.
 * Computes sorted pairwise normalized agreement s(x,y) = 1 - d_H(x,y)/n in [0, 1]
 * over all distinct pairs plus self-agreement 1.0, and returns:
 *   max_gap (largest gap in [0, 1] between consecutive observed overlaps above min_ov),
 *   n_distinct_sols, mean_dist_from_planted. */
static void compute_ogp(int n, int m, int *cl_lens, int **cl_lits,
                        const int8_t *planted, int has_planted,
                        double *out_gap, int *out_ndist, double *out_mean_ov) {
    static int8_t sols[32][MAX_VARS];
    int nsols = 0;
    if (has_planted) {
        memcpy(sols[nsols++], planted, (size_t)n);
    }
    /* 16 randomized-phase CDCL runs */
    for (int t = 0; t < 16 && nsols < 28; t++) {
        solver_reset_base(n, m, cl_lens, cl_lits);
        S.random_phase = 1;
        S.conflict_limit = 20000;
        /* Perturb initial activities to explore diverse basins */
        for (int v = 0; v < n; v++) S.activity[v] = rng_double();
        if (cdcl_solve(NULL, 0) == 1) {
            int dup = 0;
            for (int k = 0; k < nsols; k++) {
                if (memcmp(sols[k], S.val, (size_t)n) == 0) { dup = 1; break; }
            }
            if (!dup) memcpy(sols[nsols++], S.val, (size_t)n);
        }
    }
    /* 8 short WalkSAT runs to diversify */
    for (int t = 0; t < 8 && nsols < 32; t++) {
        int8_t wa[MAX_VARS];
        if (run_walksat(n, m, cl_lens, cl_lits, 10000, wa) >= 0) {
            int dup = 0;
            for (int k = 0; k < nsols; k++) {
                if (memcmp(sols[k], wa, (size_t)n) == 0) { dup = 1; break; }
            }
            if (!dup) memcpy(sols[nsols++], wa, (size_t)n);
        }
    }

    *out_ndist = nsols;
    if (nsols <= 1) {
        *out_gap = 1.0; /* Unique / completely frozen cluster */
        *out_mean_ov = 1.0;
        return;
    }

    static double ovs[1024];
    int nov = 0;
    double sum_ov = 0.0;
    for (int i = 0; i < nsols; i++) {
        for (int j = i + 1; j < nsols; j++) {
            int eq = 0;
            for (int v = 0; v < n; v++) if (sols[i][v] == sols[j][v]) eq++;
            double s = (double)eq / (double)n;
            ovs[nov++] = s;
            sum_ov += s;
        }
    }
    ovs[nov++] = 1.0; /* self-overlap anchor */
    qsort(ovs, (size_t)nov, sizeof(double), cmp_double);
    double max_gap = 0.0;
    for (int i = 0; i + 1 < nov; i++) {
        double g = ovs[i + 1] - ovs[i];
        if (g > max_gap) max_gap = g;
    }
    *out_gap = max_gap;
    *out_mean_ov = sum_ov / (double)(nov - 1);
}

int main(void) {
    S.pool_cap = 1 << 24; /* 16M ints = 64MB static pool so pointers never move */
    S.pool = (int *)malloc((size_t)S.pool_cap * sizeof(int));

    int n, m, has_planted;
    uint64_t seed;
    while (scanf("%d %d %llu %d", &n, &m, (unsigned long long *)&seed, &has_planted) == 4) {
        int8_t planted[MAX_VARS];
        if (has_planted) {
            for (int v = 0; v < n; v++) {
                int b;
                if (scanf("%d", &b) != 1) return 1;
                planted[v] = (int8_t)b;
            }
        }
        static int cl_lens[MAX_ORIG_CLAUSES];
        static int cl_buf[MAX_ORIG_CLAUSES * 8];
        static int *cl_lits[MAX_ORIG_CLAUSES];
        int pos = 0;
        for (int c = 0; c < m; c++) {
            int k;
            if (scanf("%d", &k) != 1) return 1;
            cl_lens[c] = k;
            cl_lits[c] = cl_buf + pos;
            for (int j = 0; j < k; j++) {
                int lit;
                if (scanf("%d", &lit) != 1) return 1;
                int v = abs(lit) - 1;
                int sign = (lit < 0) ? 1 : 0;
                cl_buf[pos++] = mk_lit(v, sign);
            }
        }

        rng_state = seed ? seed : 1;

        /* 1. CDCL run (deterministic VSIDS) */
        solver_reset_base(n, m, cl_lens, cl_lits);
        S.random_phase = 0;
        S.conflict_limit = 500000;
        int cdcl_res = cdcl_solve(NULL, 0);
        int64_t cdcl_dec = S.decisions;
        int64_t cdcl_confl = S.conflicts;
        double avg_lwidth = S.learned_count > 0 ? (double)S.learned_width_sum / (double)S.learned_count : 0.0;
        int max_lwidth = S.max_learned_width;

        /* Verify SAT witness if cdcl_res == 1 */
        if (cdcl_res == 1) {
            for (int c = 0; c < m; c++) {
                int ok = 0;
                for (int j = 0; j < cl_lens[c]; j++) {
                    int l = cl_lits[c][j];
                    if ((S.val[lit_var(l)] ^ lit_sign(l)) == 1) { ok = 1; break; }
                }
                if (!ok) { fprintf(stderr, "CDCL_BUG\n"); return 2; }
            }
        }

        /* 2. WalkSAT run (cap 200,000 flips) */
        int64_t ws_flips = run_walksat(n, m, cl_lens, cl_lits, 200000, NULL);

        /* 3. Blind F2 algebraic detector + Gaussian elimination */
        double delta_alg = 1.0;
        int n_xors = 0, gauss_sat = 1;
        int64_t gauss_ops = 0;
        analyze_f2_algebraic(n, m, cl_lens, cl_lits, &delta_alg, &n_xors, &gauss_sat, &gauss_ops);

        /* 4. Point-to-set freezing susceptibility chi_PTS at r = 2 and r = 3 */
        double chi_pts_r2 = -1.0, chi_pts_r3 = -1.0;
        if (has_planted) {
            chi_pts_r2 = compute_chi_pts(n, m, cl_lens, cl_lits, planted, 2);
            chi_pts_r3 = compute_chi_pts(n, m, cl_lens, cl_lits, planted, 3);
        }

        /* 5. Overlap gap width Delta_OGP */
        double delta_ogp = -1.0, mean_ov = -1.0;
        int n_dist_sols = 0;
        if (has_planted || cdcl_res == 1) {
            compute_ogp(n, m, cl_lens, cl_lits, planted, has_planted,
                        &delta_ogp, &n_dist_sols, &mean_ov);
        }

        printf("%d %lld %lld %.3f %d %lld %.6f %d %d %lld %.6f %.6f %.6f %d %.6f\n",
               cdcl_res, (long long)cdcl_dec, (long long)cdcl_confl, avg_lwidth, max_lwidth,
               (long long)ws_flips, delta_alg, n_xors, gauss_sat, (long long)gauss_ops,
               chi_pts_r2, chi_pts_r3, delta_ogp, n_dist_sols, mean_ov);
        fflush(stdout);
    }
    return 0;
}
