import Mathlib


/-!
Elementary finite-counting factors for the squarefree CRT identity. The global
arithmetic CRT equivalence is intentionally not assumed proved by these lemmas.
-/

namespace LeanMathContribution
open scoped BigOperators

/-- Weight `1-q` on the zero set and `1` elsewhere has total `card - q * zeros`. -/
theorem weighted_count {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] (q : ℤ) :
    (∑ x ∈ s, if P x then 1 - q else 1) =
      (s.card : ℤ) - q * ((s.filter P).card : ℤ) := by
  have hc : ((s.filter P).card : ℤ) + ((s.filter (fun x => ¬ P x)).card : ℤ) =
      (s.card : ℤ) := by
    exact_mod_cast s.card_filter_add_card_filter_not P
  calc
    (∑ x ∈ s, if P x then 1 - q else 1) =
        ((s.filter P).card : ℤ) * (1 - q) +
          ((s.filter (fun x => ¬ P x)).card : ℤ) := by
      rw [Finset.sum_ite]
      simp [Finset.sum_const]
      ring
    _ = (((s.filter P).card : ℤ) + ((s.filter (fun x => ¬ P x)).card : ℤ)) -
        q * ((s.filter P).card : ℤ) := by ring
    _ = (s.card : ℤ) - q * ((s.filter P).card : ℤ) := by rw [hc]

/-- Each local residue-pair space of cardinality `p²` contributes `p*(p-N)`. -/
theorem local_weight_factor {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] (p : ℕ) (hcard : Fintype.card α = p * p) :
    (∑ x : α, if P x then (1 : ℤ) - p else 1) =
      (p : ℤ) * ((p : ℤ) - ((Finset.univ.filter P).card : ℤ)) := by
  rw [weighted_count, Finset.card_univ, hcard]
  push_cast
  ring

/-- The finite sum-product theorem used after an independently proved CRT equivalence. -/
theorem independent_local_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (w : ∀ i, κ i → ℤ) :
    (∑ x : ∀ i, κ i, ∏ i, w i (x i)) = ∏ i, ∑ a, w i a := by
  exact (Fintype.prod_sum w).symm

/-- Sum factorization once a CRT equivalence and pointwise weight identity are established. -/
theorem weighted_sum_of_equiv {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (e : α ≃ (∀ i, κ i))
    (f : α → ℤ) (w : ∀ i, κ i → ℤ)
    (hf : ∀ a, f a = ∏ i, w i (e a i)) :
    (∑ a, f a) = ∏ i, ∑ b, w i b := by
  calc
    (∑ a, f a) = ∑ x : ∀ i, κ i, ∏ i, w i (x i) :=
      Fintype.sum_equiv e f (fun x => ∏ i, w i (x i)) hf
    _ = ∏ i, ∑ b, w i b := independent_local_weights w

end LeanMathContribution


namespace LeanMathContribution

open scoped BigOperators

abbrev CRTResiduePair (k : ℕ) := ZMod k × ZMod k

/-- Regroup two CRT outputs by modulus rather than by input coordinate. -/
private def crtRegroup {A B : Type*} :
    ((A × B) × (A × B)) ≃ ((A × A) × (B × B)) where
  toFun z := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  invFun z := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  left_inv := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rfl
  right_inv := by
    rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩
    rfl

/-- CRT on residue pairs, with one whole residue pair per output modulus. -/
noncomputable def crtResiduePairEquiv {m n : ℕ} (h : m.Coprime n) :
    CRTResiduePair (m * n) ≃ (CRTResiduePair m × CRTResiduePair n) :=
  let e := (ZMod.chineseRemainder h).toEquiv
  (e.prodCongr e).trans crtRegroup

section PositiveModuli

-- In scope during elaboration of the theorem statements, including their sums.
local instance crtNeZeroMul (m n : ℕ) [NeZero m] [NeZero n] :
    NeZero (m * n) :=
  ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩

/-- The forward map uses ordinary `ZMod.cast` on each input coordinate. -/
theorem crtResiduePairEquiv_apply {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (z : CRTResiduePair (m * n)) :
    crtResiduePairEquiv h z =
      (((ZMod.cast z.1 : ZMod m), (ZMod.cast z.2 : ZMod m)),
       ((ZMod.cast z.1 : ZMod n), (ZMod.cast z.2 : ZMod n))) := by
  -- This is the `to_fun` in the definition of `ZMod.chineseRemainder`.
  let c := ZMod.castHom
    (show m.lcm n ∣ m * n by simp [Nat.lcm_dvd_iff]) (ZMod m × ZMod n)
  change (((c z.1).1, (c z.2).1), ((c z.1).2, (c z.2).2)) = _
  simp only [c, ZMod.castHom_apply, Prod.fst_zmod_cast, Prod.snd_zmod_cast]

/-- A product of arbitrary local pair weights factors after summing over
all residue pairs modulo the product. Multiplication need not commute. -/
theorem sum_crt_residuePair_weights
    {R : Type*} [NonUnitalNonAssocSemiring R]
    {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (weightM : CRTResiduePair m → R) (weightN : CRTResiduePair n → R) :
    (∑ z : CRTResiduePair (m * n),
      weightM (ZMod.cast z.1, ZMod.cast z.2) *
      weightN (ZMod.cast z.1, ZMod.cast z.2)) =
    (∑ a : CRTResiduePair m, weightM a) *
    (∑ b : CRTResiduePair n, weightN b) := by
  let W : CRTResiduePair m × CRTResiduePair n → R :=
    fun t => weightM t.1 * weightN t.2
  calc
    _ = ∑ t : CRTResiduePair m × CRTResiduePair n, W t := by
      simpa only [W, crtResiduePairEquiv_apply] using
        ((crtResiduePairEquiv h).sum_comp W)
    _ = ∑ a : CRTResiduePair m, ∑ b : CRTResiduePair n,
          weightM a * weightN b := by
      rw [Fintype.sum_prod_type]
    _ = _ := (Fintype.sum_mul_sum weightM weightN).symm

end PositiveModuli

end LeanMathContribution


namespace LeanMathContribution
open scoped BigOperators

/-- The integers 1,...,m form a complete residue system, including m for zero. -/
def iccOneFinEquiv (m : ℕ) : (↥(Finset.Icc 1 m)) ≃ Fin m where
  toFun x := ⟨x.1 - 1, by have hx := Finset.mem_Icc.mp x.2; omega⟩
  invFun x := ⟨x.1 + 1, by simp only [Finset.mem_Icc]; omega⟩
  left_inv := by
    intro x
    apply Subtype.ext
    have hx := Finset.mem_Icc.mp x.2
    dsimp
    omega
  right_inv := by
    intro x
    apply Fin.ext
    simp

noncomputable def iccOneResidueEquiv (m : ℕ) [NeZero m] :
    (↥(Finset.Icc 1 m)) ≃ ZMod m :=
  (iccOneFinEquiv m).trans ((ZMod.finEquiv m).toEquiv.trans (Equiv.addRight 1))

theorem iccOneResidueEquiv_apply (m : ℕ) [NeZero m] (x : ↥(Finset.Icc 1 m)) :
    iccOneResidueEquiv m x = (x.1 : ZMod m) := by
  have hv (i : Fin m) : (ZMod.finEquiv m i).val = i.val := by
    cases m with
    | zero => exact Fin.elim0 i
    | succ m => rfl
  have hi : ZMod.finEquiv m (iccOneFinEquiv m x) = ((x.1 - 1 : ℕ) : ZMod m) := by
    have hh := ZMod.natCast_zmod_val (ZMod.finEquiv m (iccOneFinEquiv m x))
    rw [hv] at hh
    exact hh.symm
  change ZMod.finEquiv m (iccOneFinEquiv m x) + 1 = (x.1 : ZMod m)
  rw [hi]
  have h := Nat.sub_add_cancel (Finset.mem_Icc.mp x.2).1
  simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ => (n : ZMod m)) h

theorem sum_icc_one_eq_sum_residues {R : Type*} [AddCommMonoid R]
    (m : ℕ) [NeZero m] (h : ZMod m → R) :
    (∑ x ∈ Finset.Icc 1 m, h (x : ZMod m)) = ∑ z : ZMod m, h z := by
  rw [← Finset.sum_coe_sort]
  simpa only [iccOneResidueEquiv_apply] using (iccOneResidueEquiv m).sum_comp h

theorem sum_icc_pair_eq_sum_residue_pairs {R : Type*} [AddCommMonoid R]
    (m : ℕ) [NeZero m] (h : ZMod m × ZMod m → R) :
    (∑ x ∈ Finset.Icc 1 m, ∑ y ∈ Finset.Icc 1 m, h (x, y)) =
      ∑ z : ZMod m × ZMod m, h z := by
  calc
    _ = ∑ z : ZMod m, ∑ y ∈ Finset.Icc 1 m, h (z, y) :=
      sum_icc_one_eq_sum_residues m (fun x => ∑ y ∈ Finset.Icc 1 m, h (x, y))
    _ = ∑ z : ZMod m, ∑ w : ZMod m, h (z, w) := by
      apply Finset.sum_congr rfl
      intro z _
      exact sum_icc_one_eq_sum_residues m (fun w => h (z, w))
    _ = ∑ z : ZMod m × ZMod m, h z := (Fintype.sum_prod_type h).symm

theorem sum_icc_product_eq_sum_residue_pairs {R : Type*} [AddCommMonoid R]
    (m : ℕ) [NeZero m] (h : ZMod m × ZMod m → R) :
    (∑ xy ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, h (xy.1, xy.2)) =
      ∑ z : ZMod m × ZMod m, h z := by
  rw [Finset.sum_product]
  exact sum_icc_pair_eq_sum_residue_pairs m h

end LeanMathContribution


open scoped BigOperators

namespace OMA.S_oeis_a366417

/-- No nonzero assumption on `a`: when `a = 0`, the filter keeps every prime. -/
theorem primeFactors_natGcd_eq_filter (a n : ℕ) (hn : 0 < n) :
    (Nat.gcd a n).primeFactors = n.primeFactors.filter (fun p => p ∣ a) := by
  have hg : Nat.gcd a n ≠ 0 := by
    intro h
    have hd := Nat.gcd_dvd_right a n
    rw [h] at hd
    exact hn.ne' (by simpa using hd)
  ext p
  rw [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero hg,
    Nat.mem_primeFactors_of_ne_zero hn.ne', Nat.dvd_gcd_iff]
  tauto

/-- The signed divisibility test, reduced to divisibility of natural numbers. -/
theorem natCast_dvd_iff_dvd_natAbs (p : ℕ) (z : ℤ) :
    (p : ℤ) ∣ z ↔ p ∣ z.natAbs := by
  cases z with
  | ofNat m =>
      change (p : ℤ) ∣ (m : ℤ) ↔ p ∣ m
      rw [Int.natCast_dvd_natCast]
  | negSucc m =>
      change (p : ℤ) ∣ -(m.succ : ℤ) ↔ p ∣ m.succ
      rw [dvd_neg, Int.natCast_dvd_natCast]

/-- The support of the gcd weight, expressed using signed divisibility. -/
theorem primeFactors_intGcd_eq_filter (z : ℤ) (n : ℕ) (hn : 0 < n) :
    (Int.gcd z (n : ℤ)).primeFactors =
      n.primeFactors.filter (fun (p : ℕ) => (p : ℤ) ∣ z) := by
  rw [Int.gcd_def]
  change (Nat.gcd z.natAbs n).primeFactors = _
  rw [primeFactors_natGcd_eq_filter z.natAbs n hn]
  ext p
  simp only [Finset.mem_filter, natCast_dvd_iff_dvd_natAbs]

/-- The original integer-valued gcd weight as a product over the primes of `n`. -/
theorem gcdWeight_eq_prod_ite (z : ℤ) (n : ℕ) (hn : 0 < n) :
    (∏ p ∈ (Int.gcd z (n : ℤ)).primeFactors, (1 - (p : ℤ))) =
      ∏ p ∈ n.primeFactors, (if (p : ℤ) ∣ z then 1 - (p : ℤ) else 1) := by
  rw [primeFactors_intGcd_eq_filter z n hn, Finset.prod_filter]

end OMA.S_oeis_a366417


open scoped BigOperators

namespace OMA.S_oeis_a366417

def f (x y : ℤ) : ℤ := x ^ 3 - x ^ 2 - y ^ 2 - y

def T (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun p : ℕ × ℕ => Int.gcd (f p.1 p.2) n = k)).card

def A023900 (k : ℕ) : ℤ := ∏ p ∈ k.primeFactors, (1 - (p : ℤ))

def A366450 (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.Icc 1 n, (T n k : ℚ) * (A023900 k : ℚ)) / n

private theorem intGcd_mem_Icc (z : ℤ) (m : ℕ) (hm : 0 < m) :
    Int.gcd z (m : ℤ) ∈ Finset.Icc 1 m := by
  rw [Int.gcd_def]
  change Nat.gcd z.natAbs m ∈ Finset.Icc 1 m
  have hd := Nat.gcd_dvd_right z.natAbs m
  have hne : Nat.gcd z.natAbs m ≠ 0 := by
    intro h
    rw [h] at hd
    exact hm.ne' (by simpa using hd)
  exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne, Nat.le_of_dvd hm hd⟩

theorem A366450_eq_gcd_pair_sum (m : ℕ) (hm : 0 < m) :
    A366450 m =
      (1 / (m : ℚ)) *
        (∑ p ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m),
          (A023900 (Int.gcd (f p.1 p.2) (m : ℤ)) : ℚ)) := by
  let t : Finset ℕ := Finset.Icc 1 m
  let s : Finset (ℕ × ℕ) := t ×ˢ t
  let d : ℕ × ℕ → ℕ := fun p => Int.gcd (f p.1 p.2) (m : ℤ)
  let w : ℕ → ℚ := fun k => (A023900 k : ℚ)

  have hd : (s : Set (ℕ × ℕ)).MapsTo d (t : Set ℕ) := by
    intro p _
    exact intGcd_mem_Icc (f p.1 p.2) m hm

  have hfiber (k : ℕ) :
      (T m k : ℚ) * w k =
        ∑ p ∈ s.filter (fun p => d p = k), w (d p) := by
    calc
      (T m k : ℚ) * w k =
          ∑ _p ∈ s.filter (fun p => d p = k), w k := by
            change ((s.filter (fun p => d p = k)).card : ℚ) * w k = _
            simp only [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ p ∈ s.filter (fun p => d p = k), w (d p) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [(Finset.mem_filter.mp hp).2]

  have hnum : (∑ k ∈ t, (T m k : ℚ) * w k) = ∑ p ∈ s, w (d p) := by
    calc
      (∑ k ∈ t, (T m k : ℚ) * w k) =
          ∑ k ∈ t, ∑ p ∈ s.filter (fun p => d p = k), w (d p) :=
            Finset.sum_congr rfl (fun k _ => hfiber k)
      _ = ∑ p ∈ s, w (d p) := by
            simp only [Finset.sum_fiberwise_of_maps_to hd]

  change (∑ k ∈ t, (T m k : ℚ) * w k) / (m : ℚ) =
    (1 / (m : ℚ)) * (∑ p ∈ s, w (d p))
  rw [hnum, one_div, div_eq_mul_inv, mul_comm]

end OMA.S_oeis_a366417

namespace OMA.S_oeis_a366417


/-- Split the signed gcd weight over positive coprime moduli. -/
theorem A023900_intGcd_mul (z : ℤ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    A023900 (Int.gcd z ((m * n : ℕ) : ℤ)) =
      A023900 (Int.gcd z (m : ℤ)) * A023900 (Int.gcd z (n : ℤ)) := by
  unfold A023900
  rw [gcdWeight_eq_prod_ite z (m * n) (Nat.mul_pos hm hn),
      gcdWeight_eq_prod_ite z m hm, gcdWeight_eq_prod_ite z n hn,
      h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

/-- Changing the signed input by a multiple of the modulus preserves the weight. -/
theorem A023900_intGcd_congr {k : ℕ} (hk : 0 < k) {u v : ℤ}
    (huv : (k : ℤ) ∣ u - v) :
    A023900 (Int.gcd u (k : ℤ)) = A023900 (Int.gcd v (k : ℤ)) := by
  unfold A023900
  rw [gcdWeight_eq_prod_ite u k hk, gcdWeight_eq_prod_ite v k hk]
  apply Finset.prod_congr rfl
  intro p hp
  have hpk : (p : ℤ) ∣ (k : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact Nat.dvd_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ u - v := hpk.trans huv
  have he : (p : ℤ) ∣ u ↔ (p : ℤ) ∣ v := by
    constructor
    · intro hu
      simpa only [show u - (u - v) = v by ring] using (dvd_sub hu hd)
    · intro hv
      simpa only [sub_add_cancel] using (dvd_add hd hv)
  simp only [he]

end OMA.S_oeis_a366417



open scoped BigOperators

namespace OMA.S_oeis_a366417

open LeanMathContribution

section

local instance weightNeZeroMul (m n : ℕ) [NeZero m] [NeZero n] :
    NeZero (m * n) :=
  ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩

theorem sum_A023900_intGcd_crt
    {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (F : CRTResiduePair (m * n) → ℤ)
    (G : CRTResiduePair m → ℤ) (H : CRTResiduePair n → ℤ)
    (hM : ∀ t, (m : ℤ) ∣ F t - G (ZMod.cast t.1, ZMod.cast t.2))
    (hN : ∀ t, (n : ℤ) ∣ F t - H (ZMod.cast t.1, ZMod.cast t.2)) :
    (∑ t : CRTResiduePair (m * n),
      A023900 (Int.gcd (F t) ((m * n : ℕ) : ℤ))) =
    (∑ a : CRTResiduePair m, A023900 (Int.gcd (G a) (m : ℤ))) *
    (∑ b : CRTResiduePair n, A023900 (Int.gcd (H b) (n : ℤ))) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let wm : CRTResiduePair m → ℤ := fun a => A023900 (Int.gcd (G a) (m : ℤ))
  let wn : CRTResiduePair n → ℤ := fun b => A023900 (Int.gcd (H b) (n : ℤ))
  calc
    _ = ∑ t : CRTResiduePair (m * n),
          wm (ZMod.cast t.1, ZMod.cast t.2) *
          wn (ZMod.cast t.1, ZMod.cast t.2) := by
      apply Finset.sum_congr rfl
      intro t _
      dsimp only [wm, wn]
      rw [A023900_intGcd_mul (F t) hm hn h,
          A023900_intGcd_congr hm (hM t), A023900_intGcd_congr hn (hN t)]
    _ = _ := sum_crt_residuePair_weights h wm wn

end

end OMA.S_oeis_a366417

namespace OMA.S_oeis_a366417
open LeanMathContribution

noncomputable def liftPolynomial {k : ℕ} (z : CRTResiduePair k) : ℤ :=
  f (ZMod.cast z.1 : ℤ) (ZMod.cast z.2 : ℤ)

noncomputable def residueWeight (k : ℕ) (z : CRTResiduePair k) : ℤ :=
  A023900 (Int.gcd (liftPolynomial z) (k : ℤ))

theorem liftPolynomial_congr {m n : ℕ} (z : CRTResiduePair n) :
    (m : ℤ) ∣ liftPolynomial z -
      liftPolynomial ((ZMod.cast z.1 : ZMod m), (ZMod.cast z.2 : ZMod m)) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
  simp [liftPolynomial, f, ZMod.intCast_cast]

theorem residueWeight_natCast (k : ℕ) (hk : 0 < k) (x y : ℕ) :
    A023900 (Int.gcd (f x y) (k : ℤ)) = residueWeight k (x, y) := by
  apply A023900_intGcd_congr hk
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp
  simp [liftPolynomial, f, ZMod.intCast_cast]

end OMA.S_oeis_a366417

namespace OMA.S_oeis_a366417
open LeanMathContribution

theorem A366450_eq_residue_sum (m : ℕ) [NeZero m] :
    A366450 m = (1 / (m : ℚ)) * ∑ z : CRTResiduePair m, (residueWeight m z : ℚ) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [A366450_eq_gcd_pair_sum m hm]
  congr 1
  calc
    _ = ∑ xy ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m,
          (residueWeight m ((xy.1 : ZMod m), (xy.2 : ZMod m)) : ℚ) := by
      apply Finset.sum_congr rfl
      intro xy _
      exact_mod_cast residueWeight_natCast m hm xy.1 xy.2
    _ = _ := sum_icc_product_eq_sum_residue_pairs m (fun z => (residueWeight m z : ℚ))

theorem A366450_mul_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : m.Coprime n) : A366450 (m * n) = A366450 m * A366450 n := by
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero (m * n) := ⟨mul_ne_zero hm.ne' hn.ne'⟩
  have hsum : (∑ t : CRTResiduePair (m * n), residueWeight (m * n) t) =
      (∑ a : CRTResiduePair m, residueWeight m a) *
      (∑ b : CRTResiduePair n, residueWeight n b) :=
    sum_A023900_intGcd_crt h liftPolynomial liftPolynomial liftPolynomial
      (fun t => liftPolynomial_congr t) (fun t => liftPolynomial_congr t)
  have hq : (∑ t : CRTResiduePair (m * n), (residueWeight (m * n) t : ℚ)) =
      (∑ a : CRTResiduePair m, (residueWeight m a : ℚ)) *
      (∑ b : CRTResiduePair n, (residueWeight n b : ℚ)) := by
    exact_mod_cast hsum
  rw [A366450_eq_residue_sum, A366450_eq_residue_sum, A366450_eq_residue_sum, hq]
  push_cast
  ring

noncomputable def affineCount (p : ℕ) [NeZero p] : ℕ :=
  ((Finset.univ : Finset (CRTResiduePair p)).filter
    (fun z => z.1 ^ 3 - z.1 ^ 2 - z.2 ^ 2 - z.2 = 0)).card

theorem residueWeight_prime {p : ℕ} (hp : p.Prime) (z : CRTResiduePair p) :
    residueWeight p z =
      if z.1 ^ 3 - z.1 ^ 2 - z.2 ^ 2 - z.2 = 0 then 1 - (p : ℤ) else 1 := by
  unfold residueWeight A023900
  rw [gcdWeight_eq_prod_ite (liftPolynomial z) p hp.pos, hp.primeFactors,
    Finset.prod_singleton]
  have he : (p : ℤ) ∣ liftPolynomial z ↔ z.1 ^ 3 - z.1 ^ 2 - z.2 ^ 2 - z.2 = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [liftPolynomial, f, ZMod.intCast_cast]
  simp only [he]

theorem A366450_prime {p : ℕ} (hp : p.Prime) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    A366450 p = (p : ℚ) - affineCount p := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hs : (∑ z : CRTResiduePair p, residueWeight p z) =
      (p : ℤ) * ((p : ℤ) - affineCount p) := by
    simp_rw [residueWeight_prime hp]
    exact local_weight_factor _ p (by simp [CRTResiduePair])
  have hq : (∑ z : CRTResiduePair p, (residueWeight p z : ℚ)) =
      (p : ℚ) * ((p : ℚ) - affineCount p) := by exact_mod_cast hs
  rw [A366450_eq_residue_sum, hq]
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp [hpq]

end OMA.S_oeis_a366417

namespace ElevenModel

def model (R : Type*) [CommRing R] : WeierstrassCurve R where
  a₁ := 0
  a₂ := -1
  a₃ := 1
  a₄ := 0
  a₆ := 0

/-- In particular, `model (ZMod p)` is the reduction of the integral model. -/
theorem integral_baseChange (R : Type*) [CommRing R] :
    (model ℤ).baseChange R = model R := by
  change (model ℤ).map (algebraMap ℤ R) = model R
  ext <;> simp [WeierstrassCurve.map, model]

theorem model_c₄ (R : Type*) [CommRing R] :
    (model R).c₄ = (16 : R) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, model] <;> ring

theorem model_Δ (R : Type*) [CommRing R] :
    (model R).Δ = -(11 : R) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, model] <;> ring

theorem model_equation {R : Type*} [CommRing R] (x y : R) :
    (model R).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 - x ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [WeierstrassCurve.toAffine, model, sub_eq_add_neg]

theorem model_Δ_ne_zero {K : Type*} [Field K] (h11 : (11 : K) ≠ 0) :
    (model K).Δ ≠ 0 := by
  rw [model_Δ]
  exact neg_ne_zero.mpr h11

theorem isElliptic_of_eleven_ne_zero {K : Type*} [Field K]
    (h11 : (11 : K) ≠ 0) : (model K).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (model_Δ_ne_zero h11)⟩

theorem model_nonsingular {K : Type*} [Field K] (h11 : (11 : K) ≠ 0)
    (x y : K) :
    (model K).toAffine.Nonsingular x y ↔ y ^ 2 + y = x ^ 3 - x ^ 2 := by
  letI : (model K).IsElliptic := isElliptic_of_eleven_ne_zero h11
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular
    (W := (model K).toAffine) (x := x) (y := y)).symm.trans
      (model_equation x y)

abbrev E : WeierstrassCurve ℚ := model ℚ

instance instIsEllipticE : E.IsElliptic :=
  isElliptic_of_eleven_ne_zero (K := ℚ) (by norm_num)

example : AddCommGroup E.toAffine.Point := inferInstance

/-- Coordinate pairs as they occur in an affine point count. -/
abbrev Solution (K : Type*) [Field K] :=
  {xy : K × K // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1 ^ 2}

/-- Add infinity to the raw affine solutions to obtain Mathlib's points. -/
def pointsEquiv {K : Type*} [Field K] (h11 : (11 : K) ≠ 0) :
    Option (Solution K) ≃ (model K).toAffine.Point where
  toFun
    | none => .zero
    | some s => .some s.val.1 s.val.2 ((model_nonsingular h11 s.val.1 s.val.2).mpr s.property)
  invFun P := by
    cases P with
    | zero => exact none
    | some x y h => exact some ⟨(x, y), (model_nonsingular h11 x y).mp h⟩
  left_inv s := by cases s <;> rfl
  right_inv P := by cases P <;> rfl

theorem eleven_ne_zero_mod {p : ℕ} [Fact p.Prime] (hp : p ≠ 11) :
    (11 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 11 := (CharP.cast_eq_zero_iff (ZMod p) p 11).mp h
  rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hd with h1 | heq
  · exact (Fact.out : Nat.Prime p).ne_one h1
  · exact hp heq

def goodPrimePoints {p : ℕ} [Fact p.Prime] (hp : p ≠ 11) :
    Option (Solution (ZMod p)) ≃ (model (ZMod p)).toAffine.Point :=
  pointsEquiv (eleven_ne_zero_mod hp)

end ElevenModel

#print axioms ElevenModel.goodPrimePoints
namespace OMA.S_oeis_a366417

open LeanMathContribution

local instance bridgeNeZero (p : ℕ) [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

/-- Counting just the raw solution subtype does not require `p ≠ 11`. -/
theorem natCard_solution_eq_affineCount (p : ℕ) [Fact p.Prime] :
    Nat.card (ElevenModel.Solution (ZMod p)) = affineCount p := by
  classical
  have count (s : Finset (CRTResiduePair p))
      (hs : ∀ z : CRTResiduePair p,
        z ∈ s ↔ z.2 ^ 2 + z.2 = z.1 ^ 3 - z.1 ^ 2) :
      Nat.card (ElevenModel.Solution (ZMod p)) = s.card := by
    let e : ElevenModel.Solution (ZMod p) ≃ ↥s :=
      { toFun := fun z => ⟨z.val, (hs z.val).mpr z.property⟩
        invFun := fun z => ⟨z.val, (hs z.val).mp z.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc
      Nat.card (ElevenModel.Solution (ZMod p)) = Nat.card ↥s :=
        Nat.card_congr e
      _ = s.card := by simp [Nat.card_eq_fintype_card]
  unfold affineCount
  apply count
  intro z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro h <;> linear_combination -h

/-- At a good prime the extra Mathlib point is the point at infinity. -/
theorem natCard_points_eq_affineCount_add_one
    {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) :
    Nat.card (ElevenModel.model (ZMod p)).toAffine.Point =
      affineCount p + 1 := by
  classical
  calc
    Nat.card (ElevenModel.model (ZMod p)).toAffine.Point =
        Nat.card (Option (ElevenModel.Solution (ZMod p))) :=
      (Nat.card_congr (ElevenModel.goodPrimePoints hp11)).symm
    _ = Nat.card (ElevenModel.Solution (ZMod p)) + 1 := by
      simp [Nat.card_eq_fintype_card, Nat.add_comm]
    _ = affineCount p + 1 := by rw [natCard_solution_eq_affineCount p]

/-- Both subtractions are in `ℤ`, not truncated subtractions in `ℕ`. -/
theorem sub_affineCount_eq_point_trace
    {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) :
    (p : ℤ) - (affineCount p : ℤ) =
      (p : ℤ) + 1 -
        (Nat.card (ElevenModel.model (ZMod p)).toAffine.Point : ℤ) := by
  simp only [natCard_points_eq_affineCount_add_one hp11, Nat.cast_add,
    Nat.cast_one] <;> ring

/-- With the certificate at 11, the all-prime count assertion is equivalent
to the point-trace assertion just at primes other than 11. -/
theorem prime_count_H1_iff_good_point_trace (a : ℕ → ℤ)
    (h11 : (11 : ℤ) - (affineCount 11 : ℤ) = a 11) :
    (∀ (p : ℕ) (hp : p.Prime),
      letI : NeZero p := ⟨hp.ne_zero⟩
      (p : ℤ) - (affineCount p : ℤ) = a p) ↔
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 11 →
      (p : ℤ) + 1 -
        (Nat.card (ElevenModel.model (ZMod p)).toAffine.Point : ℤ) = a p) := by
  constructor
  · intro h p inst hp11
    rw [← sub_affineCount_eq_point_trace hp11]
    exact h p (Fact.out : p.Prime)
  · intro h p hp
    by_cases hb : p = 11
    · subst p
      exact h11
    · letI : Fact p.Prime := ⟨hp⟩
      exact (sub_affineCount_eq_point_trace hb).trans (h p hb)

/-- The bridge for the original rational-valued sequence itself. -/
theorem A366450_good_point_trace
    {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) :
    A366450 p =
      (((p : ℤ) + 1 -
        (Nat.card (ElevenModel.model (ZMod p)).toAffine.Point : ℤ) : ℤ) : ℚ) := by
  rw [← sub_affineCount_eq_point_trace hp11]
  push_cast
  exact A366450_prime (Fact.out : p.Prime)

/-- Sequence form of the H1 equivalence: the left side is in `ℚ`,
while the good-prime trace equality on the right is in `ℤ`. -/
theorem A366450_prime_H1_iff_good_point_trace (a : ℕ → ℤ)
    (h11 : A366450 11 = (a 11 : ℚ)) :
    (∀ p : ℕ, p.Prime → A366450 p = (a p : ℚ)) ↔
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 11 →
      (p : ℤ) + 1 -
        (Nat.card (ElevenModel.model (ZMod p)).toAffine.Point : ℤ) = a p) := by
  constructor
  · intro h p inst hp11
    have hh := h p (Fact.out : p.Prime)
    rw [A366450_good_point_trace hp11] at hh
    exact_mod_cast hh
  · intro h p hp
    by_cases hb : p = 11
    · subst p
      exact h11
    · letI : Fact p.Prime := ⟨hp⟩
      rw [A366450_good_point_trace hb, h p hb]

end OMA.S_oeis_a366417
namespace ElevenModel

/-- Exact order implies divisibility by Lagrange for the subgroup of
integer multiples of `P`. In particular one can take `n = 5`. -/
theorem dvd_natCard_of_addOrderOf_eq
    {G : Type*} [AddGroup G] [Finite G] {P : G} {n : ℕ}
    (h : addOrderOf P = n) : n ∣ Nat.card G := by
  simpa only [h] using (addOrderOf_dvd_natCard P)

/-- Identifying the order does not itself need finiteness or inverses. -/
theorem addOrderOf_eq_prime_of_killed
    {A : Type*} [AddMonoid A] {P : A} {q : ℕ}
    (hq : q.Prime) (hP : P ≠ 0) (hkill : q • P = 0) :
    addOrderOf P = q := by
  have hd : addOrderOf P ∣ q := addOrderOf_dvd_of_nsmul_eq_zero hkill
  exact ((Nat.dvd_prime hq).mp hd).resolve_left
    (fun h₁ => hP (AddMonoid.addOrderOf_eq_one_iff.mp h₁))

theorem prime_dvd_natCard_of_killed
    {G : Type*} [AddGroup G] [Finite G] {P : G} {q : ℕ}
    (hq : q.Prime) (hP : P ≠ 0) (hkill : q • P = 0) :
    q ∣ Nat.card G :=
  dvd_natCard_of_addOrderOf_eq (addOrderOf_eq_prime_of_killed hq hP hkill)

end ElevenModel