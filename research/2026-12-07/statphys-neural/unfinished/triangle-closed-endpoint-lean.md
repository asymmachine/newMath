`TauCeti.triangle_cap_projAlong_det_mul_neg` can take `(ht : 0 ≤ t)` and `[CommRing K] [LinearOrder K] [IsStrictOrderedRing K]`. The endpoint is **excluded by the other hypotheses**: the proof derives `t ≠ 0` before using `ht`. Thus the weaker public signature does not assert that any new configuration with `t = 0` exists.

### Minimal Lean change

In `TriangleProjection.lean`, use the following parameter binders in all three declarations: `triangle_cap_linearForm_mul_neg`, `triangle_cap_det_mul_neg`, and `triangle_cap_projAlong_det_mul_neg`.

```lean
    (hr : r < 1) (ht : 0 ≤ t)
```

In `triangle_cap_linearForm_mul_neg`, insert this immediately after the proof of `hbalance`:

```lean
  have ht₀ : t ≠ 0 := by
    intro he
    exact (mul_ne_zero (sub_pos.mpr hr).ne' hne)
      (by simpa only [he, zero_mul, add_zero] using hbalance)
  have ht : 0 < t := lt_of_le_of_ne ht ht₀.symm
```

The local strict `ht` lets the rest of that proof stand verbatim, including `mul_nonneg ht.le` and `sign_pos ht`. This uses the endpoint argument of the supplied `PR55006Test.cap_core` without adding a dependency on the test file.

Finally, replace the `variable` declaration immediately before the public theorem with:

```lean
variable {K V P : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [AddTorsor V P]
```

Neither the determinant helper’s body nor the public theorem’s body needs an edit. The module and public theorem docstrings should say `r < 1` and `0 ≤ t`. These are source-level edits; no compilation log was supplied.

### Why both changes hold

The relevant theorem in `RegularProjection.lean`, section `ProjAlong`, is **`Polygon.projAlong_eq_projAlong_iff`**. Its scalar assumption is `[Ring R]`, and its conclusion, with the orientation needed by the PR, is

```lean
projAlong R p₀ d x = projAlong R p₀ d y ↔ ∃ a : R, a • d = x -ᵥ y
```

Its proof uses `Submodule.Quotient.eq`, `vsub_sub_vsub_cancel_right`, and `Submodule.mem_span_singleton`. In particular, `.mp hπ₀` and `.mp hπ₁` provide exactly the two height witnesses for `triangle_cap_det_mul_neg` over a commutative ring. There is no need to divide by a coordinate of `d`, choose a complementary plane, or assume a regular projection. The private determinant calculation already has the proposed ordered-ring assumptions.

To see why the endpoint argument applies to the **public** hypotheses, put \(w=F-ᵥE\), \(L(v)=\det_b(v,w,d)\), \(X=L(C-ᵥA)\), and \(Y=L(B-ᵥC)\). Alternation gives \(L(w)=L(d)=0\). By the two height witnesses, the chord from `lineMap A C r` to `lineMap C B t` is the sum of a multiple of \(d\), the external displacement \((s_1-s_0)w\), and another multiple of \(d\). Hence \(L\) kills that chord, irrespective of the order of \(s_0,s_1\). Splitting the same chord at \(C\) gives the PR’s `hbalance`:
\[
(1-r)X+tY=0.
\]
If \(t=0\), then \((1-r)X=0\), contradicting \(1-r>0\) and \(X\ne0\). Now \(t\ge0\) implies \(t>0\), and \(tY=-(1-r)X\) gives opposite nonzero signs and \(XY<0\). Only the passage from `ht₀` to strict positivity uses the assumed lower bound on \(t\).

### Sharpness with actual projected coincidences

The following coordinate construction realizes the balance, so the examples do not rely on treating the determinants as independent scalars. Work in standard affine \(\mathbb Q^3\), with its standard basis and origin, and set
\[
d=(0,0,1),\quad E=(0,0,3),\quad F=(0,1,3).
\]
For parameters \(r,t,X,Y\), take
\[
A=(-rX,0,0),\qquad C=((1-r)X,0,1),\qquad
B=((1-r)X+Y,1,1).
\]
Since \(w=(0,1,0)\), \(\det(v,w,d)=v_1\) (the first coordinate). Thus the two determinants are exactly \(X,Y\). The cap points are
\[
\operatorname{lineMap}(A,C,r)=(0,0,r),\qquad
\operatorname{lineMap}(C,B,t)=((1-r)X+tY,t,1).
\]
With \(s_0=0,\ s_1=t\), whenever the balance holds their differences from the respective external points are **\((r-3)d\) and \(-2d\)**. These are explicit witnesses for `Polygon.projAlong_eq_projAlong_iff` in both fibres. The triangle itself is noncollinear: \(C-A=(X,0,1)\) and \(B-C=(Y,1,0)\) are independent even when a determinant vanishes.

| \(r\) | \(t\) | \(X\) | \(Y\) | Consequence |
|---:|---:|---:|---:|---|
| 1 | 1 | 1 | 0 | Closing \(r<1\) to \(r\le1\) fails, even with \(t>0\): the product is zero and the signs are not opposite. |
| 0 | −1 | 1 | 1 | Allowing negative \(t\) fails with \(r<1\): the product is positive. |
| 2 | 1 | 1 | 1 | Allowing \(r>1\) while retaining \(t>0\) likewise permits a positive product. |
| 0 | 1 | 0 | 0 | Dropping first-determinant nonvanishing loses strict negativity even with \(t>0\). |
| 0 | 0 | 0 | 1 | A \(t=0\) configuration exists **without** `hne`; it is not a counterexample to the strengthened theorem. |

Every row satisfies \((1-r)X+tY=0\), and all coordinates and height witnesses in these rows are integral, so they work over \(\mathbb Z\) as well. The asymmetry of the two endpoints is essential: at \(r=1,\ t>0\) the balance forces **\(Y=0\)**, which the premises allow; at \(r<1,\ t=0\) it forces **\(X=0\)**, which `hne` forbids.