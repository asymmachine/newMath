import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite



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


/-!
Independent coefficient-stabilization lemmas for the finite eta product used in
Left to Solve problem oeis-a366417. This file contains no invocation of the
upstream conjecture, and no `sorry` or additional axioms.
-/

namespace LeanMathContribution

open scoped BigOperators

local notation "QX" => (PowerSeries.X : PowerSeries ℤ)

noncomputable def etaFac (k : ℕ) : PowerSeries ℤ :=
  (1 - QX ^ (k + 1)) ^ 2 * (1 - QX ^ (11 * (k + 1))) ^ 2

noncomputable def etaPref (M : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.range M, etaFac k

theorem coeff_mul_X_large (P : PowerSeries ℤ) {d e : ℕ} (h : d < e) :
    PowerSeries.coeff d (P * QX ^ e) = 0 := by
  rw [PowerSeries.coeff_mul_X_pow', if_neg (Nat.not_le_of_gt h)]

theorem drop_binom (P : PowerSeries ℤ) {d e : ℕ} (h : d < e) :
    PowerSeries.coeff d (P * (1 - QX ^ e)) = PowerSeries.coeff d P := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_large P h, sub_zero]

theorem etaPref_step {d M : ℕ} (h : d ≤ M) :
    PowerSeries.coeff d (etaPref (M + 1)) =
      PowerSeries.coeff d (etaPref M) := by
  have h₁ : d < M + 1 := by omega
  have h₂ : d < 11 * (M + 1) := by omega
  rw [etaPref, Finset.prod_range_succ]
  change PowerSeries.coeff d (etaPref M * etaFac M) = _
  simp only [etaFac, pow_two, ← mul_assoc]
  rw [drop_binom _ h₂, drop_binom _ h₂, drop_binom _ h₁, drop_binom _ h₁]

theorem etaPref_extend (d M t : ℕ) (h : d ≤ M) :
    PowerSeries.coeff d (etaPref (M + t)) =
      PowerSeries.coeff d (etaPref M) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change PowerSeries.coeff d (etaPref ((M + t) + 1)) = _
    exact (etaPref_step (d := d) (M := M + t) (by omega)).trans ih

noncomputable def etaBody : PowerSeries ℤ :=
  PowerSeries.mk (fun d => PowerSeries.coeff d (etaPref d))

theorem coeff_etaBody (d M : ℕ) (h : d ≤ M) :
    PowerSeries.coeff d etaBody = PowerSeries.coeff d (etaPref M) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [etaBody] using (etaPref_extend d d t (le_refl d)).symm

noncomputable def a006571 (m : ℕ) : ℤ :=
  if m = 0 then 0 else PowerSeries.coeff (m - 1) (etaPref m)

theorem a006571_succ_body (d : ℕ) :
    a006571 (d + 1) = PowerSeries.coeff d etaBody := by
  simpa [a006571] using (coeff_etaBody d (d + 1) (by omega)).symm



/-- Original finite product definition, copied without the unproved upstream theorem. -/
noncomputable def originalA006571 (m : ℕ) : ℤ :=
  if m = 0 then 0 else
    PowerSeries.coeff (m - 1)
      (∏ k ∈ Finset.range m,
        (1 - PowerSeries.X ^ (k + 1)) ^ 2 * (1 - PowerSeries.X ^ (11 * (k + 1))) ^ 2 :
          PowerSeries ℤ)

theorem originalA006571_eq (m : ℕ) : originalA006571 m = a006571 m := by rfl

noncomputable def etaForm : PowerSeries ℤ := PowerSeries.X * etaBody

theorem etaForm_coeff_eq_original (m : ℕ) :
    PowerSeries.coeff m etaForm = originalA006571 m := by
  cases m with
  | zero => simp [etaForm, originalA006571, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    simpa [etaForm, originalA006571_eq] using (a006571_succ_body n).symm

end LeanMathContribution


open scoped BigOperators

namespace SquarefreeBridge

/-- Multiplicativity is required only for positive, coprime natural inputs. -/
def PosCoprimeMul {α : Type*} [Mul α] (f : ℕ → α) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
    f (a * b) = f a * f b

variable {α : Type*} [Mul α] {f g : ℕ → α}

/-- Induct on a finset of distinct primes. The codomain needs only `Mul`:
we use the same product decomposition on both sides. -/
theorem eq_prime_product
    (h_one : f 1 = g 1)
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : PosCoprimeMul f) (hg : PosCoprimeMul g)
    (s : Finset ℕ) :
    (∀ q ∈ s, Nat.Prime q) →
      f (∏ q ∈ s, q) = g (∏ q ∈ s, q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.prod_empty] using h_one
  | @insert p s hps ih =>
      intro hall
      have hp : p.Prime := hall p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, Nat.Prime q :=
        fun q hq => hall q (Finset.mem_insert_of_mem hq)
      have hpos : 0 < ∏ q ∈ s, q :=
        Finset.prod_pos fun q hq => (hs q hq).pos
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        apply hp.coprime_iff_not_dvd.mpr
        intro hd
        have hm : p ∈ (∏ q ∈ s, q).primeFactors :=
          (Nat.mem_primeFactors_of_ne_zero (ne_of_gt hpos)).2 ⟨hp, hd⟩
        rw [Nat.primeFactors_prod hs] at hm
        exact hps hm
      rw [Finset.prod_insert hps, hf p _ hp.pos hpos hcop,
        hg p _ hp.pos hpos hcop, h_prime p hp, ih hs]

/-- A squarefree natural is the product of its finset of prime factors.
No separate positivity premise is needed because `hsq.ne_zero` supplies it. -/
theorem eq_on_squarefree
    (h_one : f 1 = g 1)
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : PosCoprimeMul f) (hg : PosCoprimeMul g)
    {m : ℕ} (hsq : Squarefree m) : f m = g m := by
  have hs : ∀ p ∈ m.primeFactors, Nat.Prime p := by
    intro p hp
    exact ((Nat.mem_primeFactors_of_ne_zero hsq.ne_zero).1 hp).1
  simpa only [Nat.prod_primeFactors_of_squarefree hsq] using
    (eq_prime_product h_one h_prime hf hg m.primeFactors hs)

/-- With the prime and multiplicativity hypotheses fixed, agreement at `1`
is necessary and sufficient for agreement at all positive squarefree inputs. -/
theorem eq_on_pos_squarefree_iff
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : PosCoprimeMul f) (hg : PosCoprimeMul g) :
    (∀ m : ℕ, 0 < m → Squarefree m → f m = g m) ↔ f 1 = g 1 := by
  constructor
  · intro h
    exact h 1 Nat.zero_lt_one squarefree_one
  · intro h_one m _ hsq
    exact eq_on_squarefree h_one h_prime hf hg hsq

/-- Any proposed upper bound on the squarefree naturals is exceeded by a prime. -/
theorem infinite_squarefree : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite := by
  intro hfin
  obtain ⟨b, hb⟩ := hfin.bddAbove
  obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes (b + 1)
  have hmem : p ∈ Set.ofPred (Squarefree : ℕ → Prop) := hp.squarefree
  have hpb : p ≤ b := hb hmem
  omega

theorem nth_squarefree_spec (k : ℕ) :
    0 < Nat.nth (Squarefree : ℕ → Prop) k ∧
      Squarefree (Nat.nth (Squarefree : ℕ → Prop) k) := by
  have hs := Nat.nth_mem_of_infinite infinite_squarefree k
  exact ⟨Nat.pos_of_ne_zero hs.ne_zero, hs⟩

/-- For `n ≥ 1`, `n - 1` converts the one-based index to the index of `Nat.nth`.
The equality also holds at `n = 0` because natural subtraction truncates. -/
theorem eq_nth_squarefree
    (h_one : f 1 = g 1)
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : PosCoprimeMul f) (hg : PosCoprimeMul g)
    (n : ℕ) :
    f (Nat.nth (Squarefree : ℕ → Prop) (n - 1)) =
      g (Nat.nth (Squarefree : ℕ → Prop) (n - 1)) := by
  obtain ⟨hpos, hsq⟩ := nth_squarefree_spec (n - 1)
  exact (eq_on_pos_squarefree_iff h_prime hf hg).2 h_one _ hpos hsq

end SquarefreeBridge
namespace LeanMathContribution
open OMA.S_oeis_a366417

/-- A genuine remaining prime coefficient/point-count input, including p=11. -/
def PrimeTraceInput : Prop :=
  ∀ p : ℕ, ∀ hp : p.Prime,
    letI : NeZero p := ⟨hp.ne_zero⟩
    (originalA006571 p : ℚ) = (p : ℚ) - affineCount p

/-- A genuine remaining eta-coefficient Hecke multiplicativity input. -/
def CoprimeCoefficientInput : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    originalA006571 (a * b) = originalA006571 a * originalA006571 b

/-- All elementary arithmetic and indexing is discharged; precisely two independent
modular-form inputs suffice for the supplied OEIS target. Neither input is proved here. -/
theorem original_target_of_two_modular_inputs
    (htrace : PrimeTraceInput) (hmul : CoprimeCoefficientInput) (n : ℕ) :
    (originalA006571 (Nat.nth Squarefree (n - 1)) : ℚ) =
      A366450 (Nat.nth Squarefree (n - 1)) := by
  have hone : (originalA006571 1 : ℚ) = A366450 1 := by
    norm_num [originalA006571, A366450, T, A023900, f,
      PowerSeries.coeff_zero_eq_constantCoeff]
  refine SquarefreeBridge.eq_nth_squarefree
    (f := fun m => (originalA006571 m : ℚ)) (g := A366450) hone ?_ ?_ ?_ n
  · intro p hp
    exact (htrace p hp).trans (A366450_prime hp).symm
  · intro a b ha hb hab
    change (originalA006571 (a * b) : ℚ) =
      (originalA006571 a : ℚ) * (originalA006571 b : ℚ)
    exact_mod_cast hmul a b ha hb hab
  · intro a b ha hb hab
    exact A366450_mul_coprime ha hb hab

end LeanMathContribution


namespace OMA.S_oeis_a366417.SmallPrimeCert

open LeanMathContribution

section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-! Affine counts -/

theorem affineCount_2 : affineCount 2 = 4 :=
  by decide +kernel

theorem affineCount_3 : affineCount 3 = 4 :=
  by decide +kernel

theorem affineCount_5 : affineCount 5 = 4 :=
  by decide +kernel

theorem affineCount_7 : affineCount 7 = 9 :=
  by decide +kernel

theorem affineCount_11 : affineCount 11 = 10 :=
  by decide +kernel

theorem affineCount_13 : affineCount 13 = 9 :=
  by decide +kernel

/-! Coefficients of the original product -/

private noncomputable def rowOf (P : PowerSeries ℤ) (d : ℕ) : ℤ :=
  PowerSeries.coeff d P

private def binStep (e : ℕ) (a : ℕ → ℤ) (d : ℕ) : ℤ :=
  if e ≤ d then a d - a (d - e) else a d

private theorem rowOf_bin (P : PowerSeries ℤ) (e : ℕ) :
    rowOf (P * (1 - (PowerSeries.X : PowerSeries ℤ) ^ e)) =
      binStep e (rowOf P) := by
  funext d
  by_cases h : e ≤ d <;>
    simp [rowOf, binStep, mul_sub, map_sub, PowerSeries.coeff_mul_X_pow', h]

-- Two steps for the square at e = k+1; two more for the square at 11*e.
private def etaRow : ℕ → (ℕ → ℤ)
  | 0 => fun d => if d = 0 then 1 else 0
  | k + 1 =>
      binStep (11 * (k + 1))
        (binStep (11 * (k + 1))
          (binStep (k + 1) (binStep (k + 1) (etaRow k))))

private theorem etaRow_spec (M : ℕ) : rowOf (etaPref M) = etaRow M := by
  induction M with
  | zero =>
      funext d
      simp only [rowOf, etaPref, Finset.range_zero, Finset.prod_empty,
        PowerSeries.coeff_one, etaRow]
  | succ k ih =>
      have h : etaPref (k + 1) = etaPref k * etaFac k := by
        simp only [etaPref, Finset.prod_range_succ]
      rw [h]
      simp only [etaFac, pow_two, ← mul_assoc, rowOf_bin, ih, etaRow]

-- Stabilization permits exactly d prefix factors for the coefficient at d.
private theorem original_succ_cert (d : ℕ) :
    originalA006571 (d + 1) = etaRow d d := by
  calc
    originalA006571 (d + 1) = PowerSeries.coeff d (etaPref d) :=
      (originalA006571_eq (d + 1)).trans
        ((a006571_succ_body d).trans (coeff_etaBody d d (le_refl d)))
    _ = etaRow d d := congrFun (etaRow_spec d) d

theorem originalA006571_2 : originalA006571 2 = -2 :=
  (original_succ_cert 1).trans (by decide +kernel)

theorem originalA006571_3 : originalA006571 3 = -1 :=
  (original_succ_cert 2).trans (by decide +kernel)

theorem originalA006571_5 : originalA006571 5 = 1 :=
  (original_succ_cert 4).trans (by decide +kernel)

theorem originalA006571_7 : originalA006571 7 = -2 :=
  (original_succ_cert 6).trans (by decide +kernel)

theorem originalA006571_11 : originalA006571 11 = 1 :=
  (original_succ_cert 10).trans (by decide +kernel)

theorem originalA006571_13 : originalA006571 13 = 4 :=
  (original_succ_cert 12).trans (by decide +kernel)

/-! Exact comparisons, first in ℤ and then for the original ℚ target. -/

def certPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13}

private theorem mem_cases {p : ℕ} (hp : p ∈ certPrimes) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
  simpa only [certPrimes, Finset.mem_insert, Finset.mem_singleton] using hp

theorem trace_eq_original {p : ℕ} [NeZero p] (hp : p ∈ certPrimes) :
    (p : ℤ) - (affineCount p : ℤ) = originalA006571 p := by
  rcases mem_cases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [affineCount_2, originalA006571_2]
  · norm_num [affineCount_3, originalA006571_3]
  · norm_num [affineCount_5, originalA006571_5]
  · norm_num [affineCount_7, originalA006571_7]
  · norm_num [affineCount_11, originalA006571_11]
  · norm_num [affineCount_13, originalA006571_13]

theorem primecase {p : ℕ} (hp : p ∈ certPrimes) :
    A366450 p = (originalA006571 p : ℚ) := by
  have hprime : p.Prime := by
    rcases mem_cases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  haveI : NeZero p := ⟨hprime.ne_zero⟩
  calc
    A366450 p = (p : ℚ) - (affineCount p : ℚ) := A366450_prime hprime
    _ = (originalA006571 p : ℚ) := by
      exact_mod_cast trace_eq_original hp

end

end OMA.S_oeis_a366417.SmallPrimeCert

/-!
Append after the certificate source. This takes the finite-row route and needs
no derivative import. `EtaTable.table_spec` certifies *every* entry of one
computed row, not just its last entry.

The optional `etaRows%` elaborator supplies intermediate rows as integer
literals. It supplies no proofs: the kernel checks each transition against the
preceding literal row, so checking row 100 does not require recursively
expanding 100 nested row updates inside each lookup.

I don't have a Lean runner or external API client in this session; the code
below is not a report of a completed build.
-/

namespace LeanMathContribution.EtaTable

/-- Lookup with zero outside the stored row. -/
def readAt : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => readAt xs i

private def delay : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | e + 1, xs => 0 :: delay e xs

private theorem length_delay (e : ℕ) (xs : List ℤ) :
    (delay e xs).length = e + xs.length := by
  induction e with
  | zero => simp [delay]
  | succ e ih => simp [delay, ih, Nat.succ_add]

private theorem read_delay (e : ℕ) (xs : List ℤ) (i : ℕ) :
    readAt (delay e xs) i =
      if e ≤ i then readAt xs (i - e) else 0 := by
  induction e generalizing i with
  | zero => simp [delay]
  | succ e ih =>
    cases i with
    | zero => simp [delay, readAt]
    | succ i =>
      change readAt (delay e xs) i =
        if e.succ ≤ i.succ then readAt xs (i.succ - e.succ) else 0
      simpa only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub] using ih i

/-- Subtract the second row from the first, retaining the first row's width. -/
private def diffRow : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: diffRow xs ys

private theorem length_diffRow (xs ys : List ℤ) :
    (diffRow xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys <;> simp [diffRow, ih]

private theorem read_diffRow (xs ys : List ℤ) (i : ℕ) (hi : i < xs.length) :
    readAt (diffRow xs ys) i = readAt xs i - readAt ys i := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => simp [diffRow, readAt]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i (by simpa using hi)

/-- Multiply a truncated coefficient row by `1 - X^e`. In particular, no
padding of length `11 * e` is allocated if the entire shift is out of range. -/
def subShift (e : ℕ) (xs : List ℤ) : List ℤ :=
  if xs.length ≤ e then xs else diffRow xs (delay e xs)

private theorem length_subShift (e : ℕ) (xs : List ℤ) :
    (subShift e xs).length = xs.length := by
  by_cases h : xs.length ≤ e <;> simp [subShift, h, length_diffRow]

private theorem read_subShift (e : ℕ) (xs : List ℤ) (i : ℕ)
    (hi : i < xs.length) :
    readAt (subShift e xs) i =
      if e ≤ i then readAt xs i - readAt xs (i - e) else readAt xs i := by
  by_cases hskip : xs.length ≤ e
  · simp only [subShift, if_pos hskip, if_neg (show ¬ e ≤ i by omega)]
  · rw [subShift, if_neg hskip, read_diffRow _ _ _ hi, read_delay]
    by_cases h : e ≤ i <;> simp [h]

private def Fits (xs : List ℤ) (P : PowerSeries ℤ) : Prop :=
  ∀ i, i < xs.length → readAt xs i = PowerSeries.coeff i P

/-- The only power-series multiplication rule needed by the evaluator. -/
private theorem subShift_fits (e : ℕ) {xs : List ℤ} {P : PowerSeries ℤ}
    (h : Fits xs P) :
    Fits (subShift e xs) (P * (1 - (PowerSeries.X : PowerSeries ℤ) ^ e)) := by
  intro i hi
  rw [length_subShift] at hi
  have hj : i - e < xs.length := by omega
  rw [read_subShift e xs i hi, mul_sub, mul_one, map_sub,
    PowerSeries.coeff_mul_X_pow']
  by_cases he : e ≤ i <;> simp [he, h i hi, h (i - e) hj]

/-- One stage, indexed by the *positive exponent*, not by the prefix index. -/
def etaStage (e : ℕ) (xs : List ℤ) : List ℤ :=
  subShift (11 * e) (subShift (11 * e) (subShift e (subShift e xs)))

private theorem length_etaStage (e : ℕ) (xs : List ℤ) :
    (etaStage e xs).length = xs.length := by
  simp only [etaStage, length_subShift]

private theorem etaStage_fits (k : ℕ) (xs : List ℤ)
    (h : Fits xs (etaPref k)) :
    Fits (etaStage (k + 1) xs) (etaPref (k + 1)) := by
  have hp : etaPref (k + 1) = etaPref k * etaFac k := by
    simp only [etaPref, Finset.prod_range_succ]
  rw [hp]
  simpa only [etaStage, etaFac, pow_two, ← mul_assoc] using
    (subShift_fits (11 * (k + 1))
      (subShift_fits (11 * (k + 1))
        (subShift_fits (k + 1) (subShift_fits (k + 1) h))))

/-- Degrees `0,...,cap` of the empty product. -/
def seed (cap : ℕ) : List ℤ := 1 :: delay cap []

private theorem length_seed (cap : ℕ) : (seed cap).length = cap + 1 := by
  simp [seed, length_delay]

private theorem seed_fits (cap : ℕ) : Fits (seed cap) (etaPref 0) := by
  intro i _
  cases i with
  | zero => simp [seed, readAt, etaPref, PowerSeries.coeff_one]
  | succ i =>
    change readAt (delay cap []) i = PowerSeries.coeff (i + 1) (etaPref 0)
    simp [read_delay, readAt, etaPref, PowerSeries.coeff_one]

/-- Apply `n` successive stages, starting at exponent `e`. -/
def runRows : ℕ → ℕ → List ℤ → List ℤ
  | 0, _, xs => xs
  | n + 1, e, xs => runRows n (e + 1) (etaStage e xs)

private theorem length_runRows (n e : ℕ) (xs : List ℤ) :
    (runRows n e xs).length = xs.length := by
  induction n generalizing e xs with
  | zero => rfl
  | succ n ih => simp only [runRows, ih, length_etaStage]

private theorem runRows_fits (n k : ℕ) (xs : List ℤ)
    (h : Fits xs (etaPref k)) :
    Fits (runRows n (k + 1) xs) (etaPref (k + n)) := by
  induction n generalizing k xs with
  | zero => exact h
  | succ n ih =>
    change Fits (runRows n ((k + 1) + 1) (etaStage (k + 1) xs))
      (etaPref (k + (n + 1)))
    rw [show k + (n + 1) = (k + 1) + n by omega]
    exact ih (k + 1) (etaStage (k + 1) xs) (etaStage_fits k xs h)

/-- A single table for original indices `1,...,cap+1`. Building it takes
`cap` stages of a constant number of linear row traversals each. -/
def table (cap : ℕ) : List ℤ := runRows cap 1 (seed cap)

theorem table_length (cap : ℕ) : (table cap).length = cap + 1 := by
  simp only [table, length_runRows, length_seed]

theorem table_spec {i cap : ℕ} (hi : i ≤ cap) :
    originalA006571 (i + 1) = readAt (table cap) i := by
  have hf : Fits (table cap) (etaPref cap) := by
    simpa only [table, Nat.zero_add] using
      (runRows_fits cap 0 (seed cap) (seed_fits cap))
  have hin : i < (table cap).length := by
    rw [table_length]
    omega
  calc
    originalA006571 (i + 1) = a006571 (i + 1) := originalA006571_eq _
    _ = PowerSeries.coeff i etaBody := a006571_succ_body i
    _ = PowerSeries.coeff i (etaPref cap) := coeff_etaBody i cap hi
    _ = readAt (table cap) i := (hf i hin).symm

/-- Total, computable replacement, including the exceptional original index `0`. -/
def coefficient : ℕ → ℤ
  | 0 => 0
  | i + 1 => readAt (table i) i

theorem original_eq_coefficient (m : ℕ) : originalA006571 m = coefficient m := by
  cases m with
  | zero => simp [originalA006571, coefficient]
  | succ i => exact table_spec (le_refl i)

/-! Optional certificate interface for closed numerical goals. -/

/-- Check exactly `n` supplied rows; reject both missing and extra rows.
Only one stage is computed between comparisons to supplied literals. -/
def checkRows (i : ℕ) (v : ℤ) :
    ℕ → ℕ → List ℤ → List (List ℤ) → Bool
  | 0, _, xs, [] => decide (readAt xs i = v)
  | 0, _, _, _ :: _ => false
  | _ + 1, _, _, [] => false
  | n + 1, e, xs, y :: ys =>
      decide (etaStage e xs = y) && checkRows i v n (e + 1) y ys

private theorem checkRows_sound (i : ℕ) (v : ℤ) (n e : ℕ)
    (xs : List ℤ) (rows : List (List ℤ)) :
    checkRows i v n e xs rows = true → readAt (runRows n e xs) i = v := by
  induction n generalizing e xs rows with
  | zero =>
    cases rows <;> simp [checkRows, runRows]
  | succ n ih =>
    cases rows with
    | nil => simp [checkRows]
    | cons y ys =>
      intro h
      have hp : etaStage e xs = y ∧ checkRows i v n (e + 1) y ys = true := by
        simpa only [checkRows, Bool.and_eq_true, decide_eq_true_eq] using h
      change readAt (runRows n (e + 1) (etaStage e xs)) i = v
      rw [hp.1]
      exact ih (e + 1) y ys hp.2

theorem of_checked_rows {i cap : ℕ} (hi : i ≤ cap) (v : ℤ)
    (rows : List (List ℤ)) (ok : checkRows i v cap 1 (seed cap) rows = true) :
    originalA006571 (i + 1) = v :=
  (table_spec hi).trans (checkRows_sound i v cap 1 (seed cap) rows ok)


section
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem originalA006571_31 : originalA006571 31 = 7 :=
  of_checked_rows (i := 30) (cap := 30) (by decide) 7
    ([[1,-2,1,0,0,0,0,0,0,0,0,-2,4,-2,0,0,0,0,0,0,0,0,1,-2,1,0,0,0,0,0,0],[1,-2,-1,4,-1,-2,1,0,0,0,0,-2,4,2,-8,2,4,-2,0,0,0,0,-1,2,1,-4,1,2,-1,0,0],[1,-2,-1,2,3,0,-6,0,3,2,-1,-4,5,2,-4,-6,0,12,0,-6,-4,2,3,0,1,-2,-3,0,6,0,-3],[1,-2,-1,2,1,4,-4,-4,-2,0,10,-2,2,-2,-8,2,-7,10,7,2,1,-20,-1,6,9,6,-9,-6,0,6,6],[1,-2,-1,2,1,2,0,-2,-6,-2,3,4,9,4,-7,-14,-7,2,9,18,7,-8,-19,-10,-3,6,24,6,-5,-10,-5],[1,-2,-1,2,1,2,-2,2,-4,-6,1,0,10,6,4,-8,-12,-4,-9,8,15,18,-2,-10,-12,-26,3,8,26,12,10],[1,-2,-1,2,1,2,-2,0,0,-4,-3,-2,6,10,1,-2,-1,-4,-8,-10,1,12,10,8,-3,-8,-3,-16,-6,8,18],[1,-2,-1,2,1,2,-2,0,-2,0,-1,-6,4,6,5,-2,0,2,-3,-4,-10,-6,6,12,-1,-4,10,2,-2,-6,-1],[1,-2,-1,2,1,2,-2,0,-2,-2,3,-4,0,4,1,2,0,6,-2,-4,1,-12,-5,4,1,-4,4,8,5,8,15],[1,-2,-1,2,1,2,-2,0,-2,-2,1,0,2,0,-1,-2,4,6,2,0,-4,-6,-6,-2,0,-6,2,-4,7,14,16],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,6,2,-5,-4,0,10,2,4,0,-8,-5,-8,-1,-2,7,-10,-7,10,14],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,6,-3,-8,-2,6,6,4,4,-4,-7,-4,-12,-8,16,0,-6,-8,8],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,1,-6,-6,4,2,8,4,0,-3,-6,-8,-16,5,4,9,-2,-3],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-2,-4,0,0,4,8,0,1,-2,-10,-12,-3,-4,8,8,8],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,0,2,-4,2,4,4,1,2,-6,-14,1,-12,0,10,13],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,6,-2,-2,2,0,5,2,-2,-10,-1,-8,-8,2,15],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,2,0,-2,-2,1,6,-2,-6,3,-10,-4,-6,7],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,4,0,-6,-1,2,2,-6,7,-6,-6,-2,-1],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,4,-4,-5,0,-2,-2,7,-2,-2,-4,3],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,0,-3,-4,-4,-6,11,-2,2,0,1],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,1,-2,-8,-8,7,2,2,4,5],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,2,-6,-12,5,-2,6,4,9],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-2,-10,1,-4,2,8,9],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-6,3,-8,0,4,13],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,7,-6,-4,2,9],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-2,-2,-2,7],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,2,0,3],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,4,5],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,9],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7]]) (by decide +kernel)

theorem originalA006571_37 : originalA006571 37 = 3 :=
  of_checked_rows (i := 36) (cap := 36) (by decide) 3
    ([[1,-2,1,0,0,0,0,0,0,0,0,-2,4,-2,0,0,0,0,0,0,0,0,1,-2,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,-2,-1,4,-1,-2,1,0,0,0,0,-2,4,2,-8,2,4,-2,0,0,0,0,-1,2,1,-4,1,2,-1,0,0,0,0,4,-8,-4,16],[1,-2,-1,2,3,0,-6,0,3,2,-1,-4,5,2,-4,-6,0,12,0,-6,-4,2,3,0,1,-2,-3,0,6,0,-3,-2,1,4,-5,-2,4],[1,-2,-1,2,1,4,-4,-4,-2,0,10,-2,2,-2,-8,2,-7,10,7,2,1,-20,-1,6,9,6,-9,-6,0,6,6,-2,-10,2,-2,2,8],[1,-2,-1,2,1,2,0,-2,-6,-2,3,4,9,4,-7,-14,-7,2,9,18,7,-8,-19,-10,-3,6,24,6,-5,-10,-5,-4,1,8,-5,-4,3],[1,-2,-1,2,1,2,-2,2,-4,-6,1,0,10,6,4,-8,-12,-4,-9,8,15,18,-2,-10,-12,-26,3,8,26,12,10,2,-40,-12,-14,6,10],[1,-2,-1,2,1,2,-2,0,0,-4,-3,-2,6,10,1,-2,-1,-4,-8,-10,1,12,10,8,-3,-8,-3,-16,-6,8,18,22,3,-10,-15,-28,-16],[1,-2,-1,2,1,2,-2,0,-2,0,-1,-6,4,6,5,-2,0,2,-3,-4,-10,-6,6,12,-1,-4,10,2,-2,-6,-1,4,8,2,-17,-6,-3],[1,-2,-1,2,1,2,-2,0,-2,-2,3,-4,0,4,1,2,0,6,-2,-4,1,-12,-5,4,1,-4,4,8,5,8,15,-2,-11,2,-9,-24,-10],[1,-2,-1,2,1,2,-2,0,-2,-2,1,0,2,0,-1,-2,4,6,2,0,-4,-6,-6,-2,0,-6,2,-4,7,14,16,18,-1,-2,-10,-14,-18],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,6,2,-5,-4,0,10,2,4,0,-8,-5,-8,-1,-2,7,-10,-7,10,14,24,12,10,-4,-14,-7],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,6,-3,-8,-2,6,6,4,4,-4,-7,-4,-12,-8,16,0,-6,-8,8,16,10,24,7,0,1],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,1,-6,-6,4,2,8,4,0,-3,-6,-8,-16,5,4,9,-2,-3,6,0,16,13,12,10],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-2,-4,0,0,4,8,0,1,-2,-10,-12,-3,-4,8,8,8,0,-3,2,3,12,14],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,0,2,-4,2,4,4,1,2,-6,-14,1,-12,0,10,13,6,-4,4,-4,-2,12],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,6,-2,-2,2,0,5,2,-2,-10,-1,-8,-8,2,15,14,-3,-2,3,-4,5],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,2,0,-2,-2,1,6,-2,-6,3,-10,-4,-6,7,16,5,2,-8,-2,8],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,4,0,-6,-1,2,2,-6,7,-6,-6,-2,-1,8,7,10,-4,-10,5],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,4,-4,-5,0,-2,-2,7,-2,-2,-4,3,0,-1,12,4,-6,-3],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,0,-3,-4,-4,-6,11,-2,2,0,1,4,-9,4,6,2,1],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,1,-2,-8,-8,7,2,2,4,5,2,-5,-4,-2,4,9],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,2,-6,-12,5,-2,6,4,9,6,-7,0,-10,-4,11],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-2,-10,1,-4,2,8,9,10,-3,-2,-6,-12,3],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-6,3,-8,0,4,13,10,1,2,-8,-8,-5],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,7,-6,-4,2,9,14,1,6,-4,-10,-1],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-2,-2,-2,7,10,5,6,0,-6,-3],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,2,0,3,8,1,10,0,-2,1],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,4,5,4,-1,6,4,-2,5],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,9,6,-5,4,0,2,5],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,10,-3,0,-2,-2,9],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,1,2,-6,-4,5],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,6,-4,-8,3],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,0,-6,-1],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-2,1],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,5],[1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3]]) (by decide +kernel)


end

end LeanMathContribution.EtaTable

#print axioms LeanMathContribution.EtaTable.originalA006571_37
