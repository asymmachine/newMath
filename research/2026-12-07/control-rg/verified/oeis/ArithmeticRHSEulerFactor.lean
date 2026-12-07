import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Int.GCD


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

open scoped BigOperators

namespace LeanMathContribution

/-- Use [0,m) as representatives. In contrast to an arbitrary cardinality
equivalence, the inverse here is the actual natural-number cast. -/
private theorem zsum_range_rep {R : Type*} [AddCommMonoid R]
    (m : ℕ) [NeZero m] (g : ZMod m → R) :
    (∑ z : ZMod m, g z) = ∑ i ∈ Finset.range m, g (i : ZMod m) := by
  refine Finset.sum_bij' (fun z _ => z.val) (fun i _ => (i : ZMod m))
    (fun z _ => Finset.mem_range.mpr (ZMod.val_lt z))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro z _
    exact ZMod.natCast_zmod_val z
  · intro i hi
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
  · intro z _
    rw [ZMod.natCast_zmod_val]

/-- Split [0,k*m) into consecutive blocks of length m. Only the small
modulus needs to be positive; the empty-block base case is literal. -/
private theorem sum_range_residue_blocks {R : Type*} [Semiring R]
    (m : ℕ) [NeZero m] (g : ZMod m → R) (k : ℕ) :
    (∑ i ∈ Finset.range (k * m), g (i : ZMod m)) =
      (k : R) * ∑ a : ZMod m, g a := by
  have hm0 : (m : ZMod m) = 0 :=
    (ZMod.natCast_eq_zero_iff m m).2 (dvd_refl m)
  induction k with
  | zero => simp
  | succ k ih =>
    have hb (j : ℕ) : ((k * m + j : ℕ) : ZMod m) = (j : ZMod m) := by
      rw [Nat.cast_add, Nat.cast_mul, hm0, mul_zero, zero_add]
    calc
      _ = (∑ i ∈ Finset.range (k * m), g (i : ZMod m)) +
            ∑ j ∈ Finset.range m, g ((k * m + j : ℕ) : ZMod m) := by
            rw [Nat.succ_mul, Finset.sum_range_add]
      _ = _ := by
            simp only [hb, ih, ← zsum_range_rep m g, Nat.cast_succ,
              add_mul, one_mul]

/-- Uniform pushforward along the specific map `ZMod.cast`.
No coprimality of k and m is assumed. -/
theorem sum_cast_multiple {R : Type*} [Semiring R]
    (m k : ℕ) [NeZero m] [NeZero (k * m)] (g : ZMod m → R) :
    (∑ z : ZMod (k * m), g (ZMod.cast z)) =
      (k : R) * ∑ a : ZMod m, g a := by
  have hd : m ∣ k * m := ⟨k, by ac_rfl⟩
  calc
    _ = ∑ i ∈ Finset.range (k * m), g (ZMod.cast (i : ZMod (k * m))) :=
      zsum_range_rep (k * m) (fun z => g (ZMod.cast z))
    _ = _ := by
      simpa only [ZMod.cast_natCast hd] using
        (sum_range_residue_blocks m g k)

/-- Keep n as a separate parameter so callers can use `pow_succ` without
rewriting inside a sum with a modulus-dependent Fintype instance. -/
theorem sum_cast_pair_multiple {R : Type*} [Semiring R]
    (m k n : ℕ) [NeZero m] [NeZero n] (hn : n = k * m)
    (w : CRTResiduePair m → R) :
    (∑ z : CRTResiduePair n, w (ZMod.cast z.1, ZMod.cast z.2)) =
      (k : R)^2 * ∑ a : CRTResiduePair m, w a := by
  subst n
  calc
    _ = ∑ x : ZMod (k * m), ∑ y : ZMod (k * m),
          w (ZMod.cast x, ZMod.cast y) := Fintype.sum_prod_type _
    _ = ∑ x : ZMod (k * m), (k : R) *
          ∑ b : ZMod m, w (ZMod.cast x, b) := by
          apply Finset.sum_congr rfl
          intro x _
          exact sum_cast_multiple m k (fun b => w (ZMod.cast x, b))
    _ = (k : R) * ((k : R) * ∑ a : ZMod m, ∑ b : ZMod m, w (a, b)) := by
          rw [← Finset.mul_sum]
          exact congrArg (fun u : R => (k : R) * u)
            (sum_cast_multiple m k (fun a => ∑ b : ZMod m, w (a, b)))
    _ = _ := by rw [Fintype.sum_prod_type w, pow_two, mul_assoc]

/-- In particular take P to be equality to one pair, or the affine
zero predicate. This counts the preimage, not the zeros modulo n. -/
theorem card_cast_pair_preimage
    (m k n : ℕ) [NeZero m] [NeZero n] (hn : n = k * m)
    (P : CRTResiduePair m → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (CRTResiduePair n)).filter
      (fun z => P (ZMod.cast z.1, ZMod.cast z.2))).card =
      k^2 * ((Finset.univ : Finset (CRTResiduePair m)).filter P).card := by
  simpa [Finset.sum_ite] using
    (sum_cast_pair_multiple m k n hn
      (fun a => if P a then (1 : ℕ) else 0))

end LeanMathContribution

namespace OMA.S_oeis_a366417

open LeanMathContribution

private theorem primeFactors_pow_succ_base {p : ℕ} (hp : p.Prime) (t : ℕ) :
    (p^(t+1)).primeFactors = p.primeFactors := by
  ext l
  rw [Nat.mem_primeFactors_of_ne_zero (pow_ne_zero (t+1) hp.ne_zero),
      Nat.mem_primeFactors_of_ne_zero hp.ne_zero]
  constructor
  · rintro ⟨hl, hd⟩
    exact ⟨hl, hl.dvd_of_dvd_pow hd⟩
  · rintro ⟨hl, hd⟩
    have h : p ∣ p^(t+1) := ⟨p^t, by rw [pow_succ]; ac_rfl⟩
    exact ⟨hl, hd.trans h⟩

/-- First remove the exponent from the support of the gcd weight.
Only then change the representatives used by liftPolynomial. -/
theorem residueWeight_pow_succ_base {p : ℕ} (hp : p.Prime) (t : ℕ)
    (z : CRTResiduePair (p^(t+1))) :
    residueWeight (p^(t+1)) z =
      residueWeight p (ZMod.cast z.1, ZMod.cast z.2) := by
  calc
    _ = A023900 (Int.gcd (liftPolynomial z) (p : ℤ)) := by
      unfold residueWeight A023900
      rw [gcdWeight_eq_prod_ite _ _ (pow_pos hp.pos (t+1)),
          gcdWeight_eq_prod_ite _ _ hp.pos,
          primeFactors_pow_succ_base hp t]
    _ = _ := A023900_intGcd_congr hp.pos (liftPolynomial_congr (m := p) z)

theorem A366450_prime_pow_succ {p : ℕ} (hp : p.Prime) (t : ℕ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    A366450 (p^(t+1)) = (p : ℚ)^t * ((p : ℚ) - affineCount p) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p^(t+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hs :
      (∑ z : CRTResiduePair (p^(t+1)), (residueWeight (p^(t+1)) z : ℚ)) =
        ((p^t : ℕ) : ℚ)^2 * ∑ a : CRTResiduePair p, (residueWeight p a : ℚ) := by
    simp_rw [residueWeight_pow_succ_base hp t]
    exact sum_cast_pair_multiple p (p^t) (p^(t+1)) (pow_succ p t)
      (fun a => (residueWeight p a : ℚ))
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  calc
    A366450 (p^(t+1)) = (p : ℚ)^t * A366450 p := by
      rw [A366450_eq_residue_sum (p^(t+1)), A366450_eq_residue_sum p, hs]
      simp only [Nat.cast_pow, pow_succ (p : ℚ) t]
      field_simp [hpq, pow_ne_zero t hpq] <;> ring
    _ = _ := by rw [A366450_prime hp]

end OMA.S_oeis_a366417

open scoped BigOperators

namespace OMA.S_oeis_a366417

/-- Split `A366450 n` into its values on the full prime powers dividing `n`. -/
theorem A366450_eq_prod_primePowers (n : ℕ) (hn : 0 < n) :
    A366450 n =
      ∏ p ∈ n.primeFactors, A366450 (p ^ n.factorization p) := by
  have h0 : A366450 0 = 0 := by
    simp [A366450]
  have h1 : A366450 1 = 1 := by
    simpa [Finset.sum_product, A023900, Int.gcd_def] using
      (A366450_eq_gcd_pair_sum 1 (by decide))

  have hmul : ∀ a b : ℕ, a.Coprime b →
      A366450 (a * b) = A366450 a * A366450 b := by
    intro a b hab
    rcases eq_or_ne a 0 with rfl | ha
    · simp [h0]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [h0]
    exact A366450_mul_coprime
      (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hab

  simpa only [Finsupp.prod, Nat.support_factorization] using
    (Nat.multiplicative_factorization A366450 hmul h1 hn.ne')

/-- The local-factor formula for every positive `n`. Indexing by the
subtype of prime factors supplies `NeZero p.val` to `affineCount`. -/
theorem A366450_eq_prod_primeFactors (n : ℕ) (hn : 0 < n) :
    A366450 n =
      ∏ p : ↥(n.primeFactors),
        letI : NeZero p.val :=
          ⟨((Nat.mem_primeFactors_of_ne_zero hn.ne').mp p.property).1.ne_zero⟩
        (p.val : ℚ) ^ (n.factorization p.val - 1) *
          ((p.val : ℚ) - affineCount p.val) := by
  classical
  calc
    A366450 n = ∏ p ∈ n.primeFactors,
        A366450 (p ^ n.factorization p) :=
      A366450_eq_prod_primePowers n hn
    _ = ∏ p : ↥(n.primeFactors),
        A366450 (p.val ^ n.factorization p.val) := by
      rw [← Finset.prod_coe_sort]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p _
      have hp : p.val.Prime ∧ p.val ∣ n :=
        (Nat.mem_primeFactors_of_ne_zero hn.ne').mp p.property
      have hk : 0 < n.factorization p.val :=
        hp.1.factorization_pos_of_dvd hn.ne' hp.2
      have hs : (n.factorization p.val - 1) + 1 = n.factorization p.val := by
        omega
      simpa only [hs] using
        (A366450_prime_pow_succ hp.1 (n.factorization p.val - 1))

end OMA.S_oeis_a366417

namespace OMA.S_oeis_a366417
open scoped BigOperators

theorem A366450_integral (n : ℕ) (hn : 0 < n) :
    ∃ z : ℤ, (z : ℚ) = A366450 n := by
  classical
  refine ⟨∏ p : ↥(n.primeFactors),
    letI : NeZero p.val :=
      ⟨((Nat.mem_primeFactors_of_ne_zero hn.ne').mp p.property).1.ne_zero⟩
    (p.val : ℤ) ^ (n.factorization p.val - 1) *
      ((p.val : ℤ) - affineCount p.val), ?_⟩
  rw [A366450_eq_prod_primeFactors n hn]
  push_cast
  rfl

end OMA.S_oeis_a366417
#print axioms OMA.S_oeis_a366417.A366450_eq_prod_primeFactors
#print axioms OMA.S_oeis_a366417.A366450_integral

namespace OMA.S_oeis_a366417

/-- The bundled arithmetic function, with the original value at every input. -/
noncomputable def A366450AF : ArithmeticFunction ℚ :=
  ⟨A366450, by simp [A366450]⟩

@[simp] theorem A366450AF_apply (n : ℕ) : A366450AF n = A366450 n := rfl

theorem A366450AF_one : A366450AF 1 = 1 := by
  change A366450 1 = 1
  simpa using (A366450_eq_prod_primePowers 1 (by decide))

theorem A366450AF_isMultiplicative :
    ArithmeticFunction.IsMultiplicative A366450AF := by
  refine ⟨A366450AF_one, ?_⟩
  intro m n h
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [zero_mul, ArithmeticFunction.map_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [mul_zero, ArithmeticFunction.map_zero]
  exact A366450_mul_coprime (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) h

/-- Subtraction takes place in `ℚ`, not in `ℕ`. -/
noncomputable def A366450Ap {p : ℕ} (hp : p.Prime) : ℚ :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  (p : ℚ) - (affineCount p : ℚ)

theorem A366450AF_prime {p : ℕ} (hp : p.Prime) :
    A366450AF p = A366450Ap hp :=
  A366450_prime hp

open PowerSeries

/-- Its coefficient at `r` is the value at `p ^ r`, including `r = 0`. -/
noncomputable def A366450LocalSeries (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun r : ℕ => A366450AF (p ^ r)

theorem A366450LocalSeries_coeff (p r : ℕ) :
    coeff r (A366450LocalSeries p) = A366450AF (p ^ r) := by
  simp only [A366450LocalSeries, PowerSeries.coeff_mk]

theorem A366450LocalSeries_coeff_zero (p : ℕ) :
    coeff 0 (A366450LocalSeries p) = 1 := by
  rw [A366450LocalSeries_coeff, pow_zero, A366450AF_one]

theorem A366450LocalSeries_coeff_succ {p : ℕ} (hp : p.Prime) (r : ℕ) :
    coeff (r + 1) (A366450LocalSeries p) = (p : ℚ) ^ r * A366450Ap hp := by
  rw [A366450LocalSeries_coeff]
  exact A366450_prime_pow_succ hp r

local notation "Cq" => (PowerSeries.C (R := ℚ))
local notation "Xq" => (PowerSeries.X : PowerSeries ℚ)

private theorem coeff_CXq (c : ℚ) (r : ℕ) :
    coeff r (Cq c * Xq) = if r = 1 then c else 0 := by
  by_cases h : r = 1
  · subst r
    simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  · simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, h, Ne.symm h]

/-- Only `(k, 1)` on the antidiagonal of `k + 1` contributes. -/
private theorem coeff_succ_mul_CXq (S : PowerSeries ℚ) (c : ℚ) (k : ℕ) :
    coeff (k + 1) (S * (Cq c * Xq)) = coeff k S * c := by
  classical
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, 1)]
  · simp [coeff_CXq]
  · rintro ⟨i, j⟩ hij hne
    have hs : i + j = k + 1 := Finset.mem_antidiagonal.mp hij
    have hj : j ≠ 1 := by
      intro he
      have hi : i = k := by omega
      exact hne (Prod.ext hi he)
    simp only [coeff_CXq, if_neg hj, mul_zero]
  · simp [Finset.mem_antidiagonal]

theorem A366450LocalSeries_mul_coeff {p : ℕ} (hp : p.Prime) (r : ℕ) :
    coeff r (A366450LocalSeries p * (1 - Cq (p : ℚ) * Xq)) =
      coeff r (1 + Cq (A366450Ap hp - (p : ℚ)) * Xq) := by
  rw [mul_sub, mul_one, map_sub, map_add]
  cases r with
  | zero =>
    rw [A366450LocalSeries_coeff_zero]
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k =>
    have hu : coeff (k + 1) (1 : PowerSeries ℚ) = 0 := by
      rw [← map_one Cq, PowerSeries.coeff_C] <;> simp
    rw [coeff_succ_mul_CXq, A366450LocalSeries_coeff_succ hp k,
      hu, zero_add, coeff_CXq]
    cases k with
    | zero =>
      -- Degree one: the subtraction uses the constant coefficient 1.
      rw [A366450LocalSeries_coeff_zero]
      simp
    | succ j =>
      -- Degree j + 2: both terms come from the prime-power formula.
      rw [A366450LocalSeries_coeff_succ hp j, pow_succ (p : ℚ) j]
      simp <;> ring

/-- The local factor identity in `PowerSeries ℚ`, with no division. -/
theorem A366450LocalSeries_mul {p : ℕ} (hp : p.Prime) :
    A366450LocalSeries p * (1 - Cq (p : ℚ) * Xq) =
      1 + Cq (A366450Ap hp - (p : ℚ)) * Xq :=
  PowerSeries.ext (A366450LocalSeries_mul_coeff hp)

end OMA.S_oeis_a366417

#print axioms OMA.S_oeis_a366417.A366450AF_isMultiplicative
#print axioms OMA.S_oeis_a366417.A366450LocalSeries_mul