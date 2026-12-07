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


end LeanMathContribution.EtaTable
namespace LeanMathContribution.EtaTable.Split101
set_option maxRecDepth 32768
private def row0 : List ℤ := seed 100
private def row1 : List ℤ := [1,-2,1,0,0,0,0,0,0,0,0,-2,4,-2,0,0,0,0,0,0,0,0,1,-2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem step1 : etaStage 1 row0 = row1 := by decide +kernel
private def row2 : List ℤ := [1,-2,-1,4,-1,-2,1,0,0,0,0,-2,4,2,-8,2,4,-2,0,0,0,0,-1,2,1,-4,1,2,-1,0,0,0,0,4,-8,-4,16,-4,-8,4,0,0,0,0,-1,2,1,-4,1,2,-1,0,0,0,0,-2,4,2,-8,2,4,-2,0,0,0,0,1,-2,-1,4,-1,-2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem step2 : etaStage 2 row1 = row2 := by decide +kernel
private def row3 : List ℤ := [1,-2,-1,2,3,0,-6,0,3,2,-1,-4,5,2,-4,-6,0,12,0,-6,-4,2,3,0,1,-2,-3,0,6,0,-3,-2,1,4,-5,-2,4,6,0,-12,0,6,4,-2,-1,-4,-3,6,9,0,-18,0,9,6,-3,-6,3,0,0,0,0,0,0,0,0,0,-6,12,6,-12,-18,0,36,0,-18,-12,6,12,-6,0,0,0,0,0,0,0,0,0,3,-6,-3,6,9,0,-18,0,9,6,-3,-4,-1]
private theorem step3 : etaStage 3 row2 = row3 := by decide +kernel
private def row4 : List ℤ := [1,-2,-1,2,1,4,-4,-4,-2,0,10,-2,2,-2,-8,2,-7,10,7,2,1,-20,-1,6,9,6,-9,-6,0,6,6,-2,-10,2,-2,2,8,-2,7,-10,-7,-2,-1,20,1,-6,-9,-6,9,6,0,-6,-6,2,10,4,-10,-8,4,8,17,-14,-17,-10,1,40,-4,0,-12,-24,12,-12,24,12,0,4,-40,-4,16,20,8,-20,-20,8,20,16,-4,-40,-2,12,18,12,-18,-12,0,12,12,-4,-20,0,4]
private theorem step4 : etaStage 4 row3 = row4 := by decide +kernel
private def row5 : List ℤ := [1,-2,-1,2,1,2,0,-2,-6,-2,3,4,9,4,-7,-14,-7,2,9,18,7,-8,-19,-10,-3,6,24,6,-5,-10,-5,-4,1,8,-5,-4,3,12,3,0,-5,-20,-7,8,19,10,3,-6,-24,-6,5,10,5,4,-1,-4,-3,0,5,-8,5,0,-3,-4,-1,4,6,8,4,-4,-23,-4,3,8,13,6,-4,-14,0,2,0,0,0,-2,0,14,4,-6,-18,2,2,-6,18,-6,-4,2,24,6,-14,-26,-22]
private theorem step5 : etaStage 5 row4 = row5 := by decide +kernel
private def row6 : List ℤ := [1,-2,-1,2,1,2,-2,2,-4,-6,1,0,10,6,4,-8,-12,-4,-9,8,15,18,-2,-10,-12,-26,3,8,26,12,10,2,-40,-12,-14,6,10,26,25,-10,0,-22,-18,-20,14,18,8,30,-7,-10,-30,-10,-6,-4,40,16,6,-10,-2,-22,-17,2,8,6,-6,24,-7,8,9,0,-18,-24,0,-12,10,22,39,-2,-20,-18,-30,0,9,30,21,2,-13,-36,-18,12,26,20,4,-10,-20,-28,0,28,34,4,-4]
private theorem step6 : etaStage 6 row5 = row6 := by decide +kernel
private def row7 : List ℤ := [1,-2,-1,2,1,2,-2,0,0,-4,-3,-2,6,10,1,-2,-1,-4,-8,-10,1,12,10,8,-3,-8,-3,-16,-6,8,18,22,3,-10,-15,-28,-16,-4,9,44,27,14,-4,-28,-28,-30,-12,18,23,32,20,-12,-17,-30,-20,8,8,30,32,8,-1,-48,-31,-16,-16,18,31,38,45,0,-24,-22,-50,-20,-23,6,47,38,26,8,-17,-14,-30,-44,7,18,31,18,-4,4,-15,-26,-16,0,30,24,5,4,-9,-22,-13]
private theorem step7 : etaStage 7 row6 = row7 := by decide +kernel
private def row8 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,0,-1,-6,4,6,5,-2,0,2,-3,-4,-10,-6,6,12,-1,-4,10,2,-2,-6,-1,4,8,2,-17,-6,-3,-8,-17,8,18,26,23,12,-2,-14,-12,-48,-28,-6,13,16,23,26,13,16,-11,-20,-12,4,5,-18,-3,-14,-9,-10,-13,10,30,66,18,18,-10,-26,-53,-62,-44,-10,43,36,67,44,47,-18,-42,-58,-45,-20,-22,16,24,64,15,-2,-2,-4,0,-18,-7,-2,18]
private theorem step8 : etaStage 8 row7 = row8 := by decide +kernel
private def row9 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,3,-4,0,4,1,2,0,6,-2,-4,1,-12,-5,4,1,-4,4,8,5,8,15,-2,-11,2,-9,-24,-10,-8,-15,4,16,22,18,42,20,-6,2,-20,-45,-38,-31,-28,-18,24,38,32,68,44,18,4,-4,-52,-57,-54,-53,-36,-1,28,35,72,77,50,31,8,-44,-56,-76,-66,-84,-18,28,50,90,78,69,40,5,-40,-76,-100,-74,-56,-2,20,70,76,83,62,28,-8,-59]
private theorem step9 : etaStage 9 row8 = row9 := by decide +kernel
private def row10 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,0,2,0,-1,-2,4,6,2,0,-4,-6,-6,-2,0,-6,2,-4,7,14,16,18,-1,-2,-10,-14,-18,-18,-27,-16,-13,14,35,42,39,38,26,4,-10,-38,-48,-74,-65,-58,-11,20,54,76,93,84,74,26,-3,-60,-109,-106,-135,-80,-46,26,54,126,127,140,100,48,-6,-78,-136,-158,-130,-102,-29,8,104,116,156,120,127,8,-53,-106,-151,-128,-112,-60,-3,76,96,174,117]
private theorem step10 : etaStage 10 row9 = row10 := by decide +kernel
private def row11 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,6,2,-5,-4,0,10,2,4,0,-8,-5,-8,-1,-2,7,-10,-7,10,14,24,12,10,-4,-14,-7,-24,-15,-24,-39,-18,-5,38,37,56,54,34,28,12,-9,-34,-77,-110,-96,-60,-32,10,67,86,123,106,132,84,42,-42,-136,-150,-172,-156,-124,-60,27,72,155,208,195,212,78,10,-89,-126,-207,-220,-179,-144,-49,26,148,200,217,180,107,56,-1,-128,-135,-188,-150,-158,-35]
private theorem step11 : etaStage 11 row10 = row11 := by decide +kernel
private def row12 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,6,-3,-8,-2,6,6,4,4,-4,-7,-4,-12,-8,16,0,-6,-8,8,16,10,24,7,0,1,-18,-34,-8,-25,-28,-31,-6,13,28,57,54,41,58,28,4,-6,-64,-72,-112,-94,-92,-45,4,60,58,135,128,157,160,51,8,-71,-120,-204,-198,-191,-128,-118,6,34,186,254,250,223,196,108,-14,-110,-182,-227,-306,-200,-266,-75,10,113,152,289,252,250,172,103,-2,-136]
private theorem step12 : etaStage 12 row11 = row12 := by decide +kernel
private def row13 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,1,-6,-6,4,2,8,4,0,-3,-6,-8,-16,5,4,9,-2,-3,6,0,16,13,12,10,4,-14,-34,-28,-24,-17,-16,-13,12,13,36,34,52,52,64,26,-14,-22,-58,-74,-102,-91,-86,-41,-24,20,54,115,164,154,124,122,62,-7,-80,-142,-194,-193,-206,-194,-124,-72,84,135,226,254,302,241,204,89,-12,-77,-206,-290,-338,-336,-286,-174,-84,74,194,276,324,358]
private theorem step13 : etaStage 13 row12 = row13 := by decide +kernel
private def row14 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-2,-4,0,0,4,8,0,1,-2,-10,-12,-3,-4,8,8,8,0,-3,2,3,12,14,14,3,-4,-34,-28,-34,-18,-13,4,15,12,12,28,29,50,46,38,39,-6,-31,-72,-68,-104,-67,-80,-35,-38,21,40,88,118,138,154,124,108,27,-10,-98,-122,-200,-180,-250,-180,-147,-36,-12,120,181,262,282,290,268,182,118,-36,-77,-290,-290,-412,-312,-348,-213,-164,38]
private theorem step14 : etaStage 14 row13 = row14 := by decide +kernel
private def row15 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,0,2,-4,2,4,4,1,2,-6,-14,1,-12,0,10,13,6,-4,4,-4,-2,12,12,5,14,-9,-24,-22,-30,-30,-14,11,18,8,26,13,22,19,30,37,50,22,-8,-24,-70,-67,-110,-62,-60,-32,-6,2,40,65,72,102,142,137,108,97,16,-25,-98,-162,-194,-198,-162,-202,-118,-88,8,35,164,220,274,295,284,248,172,91,-78,-152,-206,-315,-372,-362]
private theorem step15 : etaStage 15 row14 = row15 := by decide +kernel
private def row16 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,6,-2,-2,2,0,5,2,-2,-10,-1,-8,-8,2,15,14,-3,-2,3,-4,5,6,1,10,1,2,-23,-8,-26,-30,-16,2,16,20,17,28,-1,10,28,24,34,26,21,-22,-7,-72,-71,-90,-52,-54,-28,-6,39,24,33,56,84,100,123,126,79,108,-27,-56,-126,-124,-193,-176,-199,-106,-132,-70,-32,50,77,182,231,258,353,250,212,112,91,-96,-121]
private theorem step16 : etaStage 16 row15 = row16 := by decide +kernel
private def row17 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,2,0,-2,-2,1,6,-2,-6,3,-10,-4,-6,7,16,5,2,-8,-2,8,4,2,2,-5,6,-5,-8,-9,-16,-16,-24,-13,22,19,28,5,-2,18,22,19,26,15,14,8,-28,-19,-56,-41,-72,-71,-42,-14,22,18,6,37,42,72,86,100,114,91,56,38,-18,-69,-100,-170,-156,-181,-126,-116,-94,-89,-38,0,78,130,232,253,274,287,236,203]
private theorem step17 : etaStage 17 row16 = row17 := by decide +kernel
private def row18 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,4,0,-6,-1,2,2,-6,7,-6,-6,-2,-1,8,7,10,-4,-10,5,2,5,8,-6,-4,-3,4,-17,2,-7,-14,-23,-6,8,20,19,6,4,14,13,20,26,8,16,-18,2,-34,-13,-30,-38,-70,-47,-32,0,8,9,2,36,36,65,92,70,104,67,78,-3,20,-41,-50,-134,-142,-147,-108,-145,-100,-125,-68,-55,18,79,134,192,216,300]
private theorem step18 : etaStage 18 row17 = row18 := by decide +kernel
private def row19 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,4,-4,-5,0,-2,-2,7,-2,-2,-4,3,0,-1,12,4,-6,-3,2,-2,6,5,0,-6,2,-7,-12,3,-4,-18,-6,-4,10,-2,10,22,8,9,14,10,14,23,-10,-4,-6,-10,-22,-16,-26,-36,-40,-33,-20,-7,-16,13,12,30,48,48,68,100,78,48,48,12,12,-17,-54,-75,-88,-142,-112,-125,-126,-114,-92,-79,2,0,64,146]
private theorem step19 : etaStage 19 row18 = row19 := by decide +kernel
private def row20 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,0,-3,-4,-4,-6,11,-2,2,0,1,4,-9,4,6,2,1,-6,-2,2,-2,6,3,4,-2,-6,-13,0,-16,0,-9,8,4,-10,13,16,13,14,14,4,17,-14,3,-10,2,0,-15,-20,-2,-32,-22,-40,-4,-24,-27,-10,9,22,26,46,59,98,50,62,25,44,18,-6,-21,-14,-80,-62,-113,-84,-118,-108,-130,-80,-86,-58,-31]
private theorem step20 : etaStage 20 row19 = row20 := by decide +kernel
private def row21 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,1,-2,-8,-8,7,2,2,4,5,2,-5,-4,-2,4,9,-2,-10,2,-6,2,4,8,5,4,0,-20,-14,-4,-11,4,-3,6,9,8,8,8,24,12,13,-8,-7,-16,-9,0,-7,0,9,-2,-20,-22,-19,-28,-16,-32,-17,-2,-1,12,49,66,76,62,48,44,16,18,6,-10,-32,-18,-42,-68,-66,-64,-97,-82,-117,-96,-109]
private theorem step21 : etaStage 21 row20 = row21 := by decide +kernel
private def row22 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,2,-6,-12,5,-2,6,4,9,6,-7,0,-10,-4,11,6,-6,-6,-6,-2,0,12,4,6,15,-2,-27,-6,-17,-4,-15,0,20,14,16,4,5,12,31,-8,5,-18,-15,-18,-16,-10,1,30,15,-12,5,-32,-5,-42,-40,-22,-19,0,10,40,40,80,56,78,38,26,25,-6,-50,-34,-16,-28,-39,-4,-68,-12,-74,-84,-99]
private theorem step22 : etaStage 22 row21 = row22 := by decide +kernel
private def row23 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-2,-10,1,-4,2,8,9,10,-3,-2,-6,-12,3,8,2,-2,-14,-2,-4,8,8,8,12,8,-4,-14,-12,-14,-25,-18,6,26,17,22,17,-6,18,0,15,-2,-11,-16,-38,-20,-12,2,13,30,22,0,9,-8,-31,-56,-54,-32,-8,26,27,24,66,62,68,54,61,38,-26,-30,-61,-60,-42,-20,-21,-6,-5,-4,-35]
private theorem step23 : etaStage 23 row22 = row23 := by decide +kernel
private def row24 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-6,3,-8,0,4,13,10,1,2,-8,-8,-5,0,4,6,-10,-10,-4,4,4,12,14,8,1,4,-15,-4,-28,-32,-14,6,21,24,30,16,16,-12,10,-2,15,-8,-30,-34,-26,-16,-12,14,28,18,34,16,21,-12,-57,-74,-45,-20,-13,24,33,70,40,56,69,68,46,18,-29,-56,-56,-72,-69,-20,-35,-2,2]
private theorem step24 : etaStage 24 row23 = row24 := by decide +kernel
private def row25 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,7,-6,-4,2,9,14,1,6,-4,-10,-1,-8,-4,8,-2,-6,-12,4,0,8,18,10,1,12,-2,-12,-13,-30,-21,-18,-1,22,24,30,33,-4,14,-6,2,8,-12,-22,-34,-22,-34,-16,11,16,22,40,32,36,7,-42,-44,-52,-60,-34,-7,30,59,36,77,44,52,68,35,0,-20,-36,-83,-68,-70,-66,-45]
private theorem step25 : etaStage 25 row24 = row25 := by decide +kernel
private def row26 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-2,-2,-2,7,10,5,6,0,-6,-3,-4,-12,0,0,2,-8,-4,0,4,14,14,3,12,6,4,-26,-20,-14,-20,-18,-4,20,18,39,14,17,8,14,-4,-9,-14,-12,-26,-34,-30,-23,-6,19,16,32,52,40,12,-6,-14,-49,-64,-54,-24,-11,34,48,48,44,60,57,38,36,12,-15,-28,-74,-88,-88]
private theorem step26 : etaStage 26 row25 = row26 := by decide +kernel
private def row27 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,2,0,3,8,1,10,0,-2,1,-6,-8,-8,-8,4,0,0,-8,4,10,10,7,14,6,12,-10,-30,-9,-18,-15,-16,1,10,25,14,27,12,23,18,-5,-10,-17,-14,-28,-26,-31,-32,-7,8,7,40,28,56,39,12,-11,-30,-39,-54,-42,-38,20,8,25,28,53,56,64,38,29,36,-14,-38,-62]
private theorem step27 : etaStage 27 row26 = row27 := by decide +kernel
private def row28 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,4,5,4,-1,6,4,-2,5,-2,-10,-4,-16,-4,2,8,-4,-4,10,6,3,18,8,12,-2,-14,-19,-10,-18,-18,-6,-4,24,-4,25,16,19,28,12,4,3,-18,-29,-30,-17,-36,-27,-10,-5,10,15,32,55,64,12,2,-7,-22,-41,-50,-29,-10,-29,2,8,14,66,50,55,68,42,14,-8]
private theorem step28 : etaStage 28 row27 = row28 := by decide +kernel
private def row29 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,9,6,-5,4,0,2,5,2,-6,-6,-12,-12,-6,10,4,0,2,6,-1,14,12,14,-2,-6,-3,-20,-10,-18,-13,-16,15,0,14,10,21,18,14,22,12,12,-17,-30,-34,-32,-21,-26,-17,6,-19,14,30,68,36,32,18,10,-5,-34,-16,-54,-22,-42,-20,-26,15,24,37,58,62,68,54]
private theorem step29 : etaStage 29 row28 = row29 := by decide +kernel
private def row30 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,10,-3,0,-2,-2,9,2,-2,-2,-14,-8,-14,2,6,8,6,-2,-1,10,8,18,0,-6,5,-4,-20,-10,-13,-20,-2,-14,23,4,22,16,2,18,22,22,8,-8,-18,-48,-30,-30,-23,-2,-17,-12,8,38,39,44,20,42,20,-2,10,-20,-43,-36,-53,-42,-27,-10,14,16,32,38,76]
private theorem step30 : etaStage 30 row29 = row30 := by decide +kernel
private def row31 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,1,2,-6,-4,5,6,-2,2,-10,-10,-10,-6,-2,10,14,2,-9,10,4,14,4,-4,5,4,-4,-20,-5,-20,-6,-28,4,8,21,22,7,2,16,26,10,18,-1,-22,-30,-38,-40,-18,-15,-6,-12,24,5,42,31,32,24,30,35,2,-3,-30,-18,-78,-38,-54,-20,10,5,-4,30]
private theorem step31 : etaStage 31 row30 = row31 := by decide +kernel
private def row32 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,6,-4,-8,3,2,2,2,-6,-6,-12,-2,-10,2,16,10,-5,2,4,10,0,0,7,4,4,-4,-15,-12,-6,-32,-10,-8,20,16,18,12,7,16,12,14,17,-4,-9,-28,-32,-34,-44,-14,4,8,-3,16,25,38,13,22,39,34,12,6,-6,-20,-39,-62,-61,-32,-15,-12,3]
private theorem step32 : etaStage 32 row31 = row32 := by decide +kernel
private def row33 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,0,-6,-1,0,-2,6,-6,-2,-8,-4,-6,-6,8,12,3,6,-4,10,-4,-4,11,6,4,4,1,-22,2,-32,-14,-22,4,18,7,18,22,12,9,12,11,8,1,-6,-27,-16,-44,-42,-17,14,-9,12,5,40,15,6,30,26,16,28,23,-12,25,-40,-38,-64,-48,-42,-25]
private theorem step33 : etaStage 33 row32 = row33 := by decide +kernel
private def row34 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-2,1,-4,-4,2,-2,-2,-4,0,-8,-2,0,4,5,14,0,2,-4,-8,7,10,6,4,9,-6,-8,-24,-14,-26,-10,2,9,10,23,22,10,14,16,-2,11,-2,-13,-10,-31,-32,-29,-6,-16,-4,11,24,23,16,10,12,7,20,17,24,26,20,-10,-18,-49,-70,-40]
private theorem step34 : etaStage 34 row33 = row34 := by decide +kernel
private def row35 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,5,-2,-8,0,-6,2,-4,4,-4,-4,4,-4,-3,16,8,6,-12,-8,3,6,10,6,9,2,8,-34,-6,-26,-14,-12,-7,12,15,26,15,10,23,8,8,4,-11,-2,-33,-18,-24,-8,-20,-10,-18,20,17,28,26,0,-11,6,8,6,34,28,43,6,3,-48,-37]
private theorem step35 : etaStage 35 row34 = row35 := by decide +kernel
private def row36 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,2,-6,-4,-8,-2,0,4,0,0,2,0,-11,8,10,14,-8,-16,3,2,6,10,11,2,16,-18,-16,-18,-14,-16,-21,-4,17,18,19,18,14,10,23,6,2,-4,-27,-26,-18,-2,-27,-4,-8,-8,0,12,48,20,-17,-4,-10,-8,15,24,23,66,20,0,-9]
private theorem step36 : etaStage 36 row35 = row36 := by decide +kernel
private def row37 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-2,-2,-12,-4,-4,8,0,4,6,-2,-7,0,2,16,0,-12,-5,2,2,6,15,4,16,-10,0,-28,-6,-16,-25,-18,1,20,11,22,22,4,20,16,9,14,-22,-24,-28,-2,-29,-10,-7,12,-12,-4,19,32,13,-6,-14,-18,-3,0,18,34,52,24,32]
private theorem step37 : etaStage 37 row36 = row37 := by decide +kernel
private def row38 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,2,-10,-8,-6,4,4,4,10,2,-9,4,-6,8,2,-4,-1,-6,2,2,11,8,18,-10,8,-12,-16,-8,-25,-22,-13,4,13,14,26,12,14,16,14,16,1,-14,-19,-16,-31,-18,-21,14,3,-6,19,4,12,14,-6,-18,-7,-10,-10,24,19,44,28]
private theorem step38 : etaStage 38 row37 = row38 := by decide +kernel
private def row39 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-6,-6,-10,2,0,8,10,6,-5,2,-2,0,-6,-2,7,-2,-6,2,7,4,22,-8,8,-4,0,-18,-17,-22,-17,-10,-3,16,18,16,22,10,14,24,-2,4,-4,-2,-38,-24,-31,-6,-3,10,12,14,0,14,1,-20,3,-10,-14,4,5,6,47]
private theorem step39 : etaStage 39 row38 = row39 := by decide +kernel
private def row40 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-2,-8,-2,-2,4,14,6,-1,6,-4,4,-14,-10,9,6,-2,-6,7,0,18,-4,10,-4,8,-2,-27,-14,-17,-14,-17,0,20,8,26,18,8,24,6,4,9,8,-19,-26,-30,-20,-25,-2,20,8,5,12,17,-12,-12,-10,-4,4,-9,0,5]
private theorem step40 : etaStage 40 row39 = row40 := by decide +kernel
private def row41 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-4,0,-6,2,10,10,-1,10,0,2,-10,-18,1,8,6,-2,-1,0,14,-8,14,-2,8,6,-11,-24,-9,-14,-21,-14,4,10,18,22,16,18,6,12,9,24,-14,-12,-27,-14,-32,-28,6,10,-9,18,10,14,12,-24,-17,4,1,-10,5]
private theorem step41 : etaStage 41 row40 = row41 := by decide +kernel
private def row42 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,4,-4,-2,8,6,3,10,4,6,-12,-14,-7,0,8,6,3,-8,14,-12,10,2,10,6,-3,-8,-19,-6,-21,-18,-10,-6,20,14,20,26,0,12,17,24,2,-4,-18,-16,-21,-30,-13,-8,-9,-2,8,8,33,10,-15,-8,-12,-10,5]
private theorem step42 : etaStage 42 row41 = row42 := by decide +kernel
private def row43 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,0,0,4,4,-1,14,4,10,-8,-16,-3,-8,0,8,11,-4,6,-12,6,-2,14,8,-3,0,-3,-16,-13,-18,-14,-20,4,16,12,30,8,6,17,32,2,12,-10,-4,-28,-24,-10,-22,-20,-6,-14,0,19,32,14,4,-8,-22,-8]
private theorem step43 : etaStage 43 row42 = row43 := by decide +kernel
private def row44 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,4,6,0,-3,10,8,10,-4,-12,-5,-4,-8,0,13,4,10,-20,6,-6,10,12,-1,0,5,0,-23,-10,-14,-24,-10,0,14,22,12,14,11,32,10,12,6,4,-16,-28,-9,-24,-29,-12,-11,-26,9,12,28,34,-1,-8,-4]
private theorem step44 : etaStage 44 row43 = row44 := by decide +kernel
private def row45 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,10,2,-7,8,4,14,-4,-8,-1,-6,-4,-8,5,6,18,-16,-2,-6,6,8,3,2,5,8,-7,-20,-6,-24,-14,-14,-2,24,4,18,19,26,10,20,6,20,-8,-16,-13,-20,-36,-26,-12,-18,-10,-2,6,42,21,0,5]
private theorem step45 : etaStage 45 row44 = row45 := by decide +kernel
private def row46 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,6,-5,4,2,10,0,-8,3,-2,-6,-4,-3,-2,20,-8,2,-14,6,4,-1,6,7,8,1,-4,-16,-16,-14,-18,-16,8,6,10,23,34,4,20,14,20,8,-8,-1,-24,-32,-30,-31,-24,3,-16,-1,16,27,16,5]
private theorem step46 : etaStage 46 row45 = row46 := by decide +kernel
private def row47 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-1,6,-2,8,-4,-4,3,2,-2,-6,1,-10,12,-6,10,-10,-2,4,-5,2,11,10,1,4,0,-26,-6,-18,-20,-6,-10,12,15,38,12,14,14,28,8,8,7,-12,-36,-26,-35,-40,-8,-8,-10,14,8,18,19]
private theorem step47 : etaStage 47 row46 = row47 := by decide +kernel
private def row48 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,10,0,4,-6,-8,7,2,2,-2,-1,-6,4,-14,12,-2,2,-4,-5,-2,7,14,3,4,8,-10,-16,-10,-20,-10,-24,-4,17,30,16,22,8,28,16,8,23,-4,-24,-30,-31,-44,-24,-16,-7,0,11,4,28]
private theorem step48 : etaStage 48 row47 = row48 := by decide +kernel
private def row49 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,4,6,-10,-10,3,6,2,2,3,-8,8,-22,4,0,10,0,-13,-2,3,10,7,6,8,-2,0,-20,-12,-10,-28,-18,1,32,8,26,16,22,16,16,23,12,-16,-18,-35,-40,-28,-32,-15,6,-8,2,19]
private theorem step49 : etaStage 49 row48 = row49 := by decide +kernel
private def row50 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,10,-8,-14,1,2,6,2,7,-4,6,-18,-4,-8,12,8,-9,-10,3,6,3,10,10,-2,8,-4,-22,-2,-28,-22,-13,16,10,18,20,30,10,16,31,12,0,-10,-23,-44,-24,-36,-31,-2,-2,-14,12]
private theorem step50 : etaStage 50 row49 = row50 := by decide +kernel
private def row51 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-4,-12,-3,0,2,6,7,0,10,-20,0,-16,4,10,-1,-6,-5,6,-1,6,14,0,8,4,-6,-12,-20,-22,-17,2,-6,20,12,34,18,10,31,20,0,6,-15,-32,-28,-32,-35,-18,-10,-8,-4]
private theorem step51 : etaStage 51 row50 = row51 := by decide +kernel
private def row52 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-8,-1,-4,0,2,11,0,14,-16,-2,-12,-4,2,1,2,-1,-2,-1,2,10,4,10,4,2,4,-30,-14,-17,-2,-20,4,14,26,22,18,25,20,8,6,1,-24,-16,-36,-31,-22,-26,-16,2]
private theorem step52 : etaStage 52 row51 = row52 := by decide +kernel
private def row53 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,3,-2,-4,0,7,4,14,-12,2,-14,0,-6,-7,4,7,2,-9,2,6,0,14,6,2,12,-14,-24,-9,-2,-24,-10,-2,28,14,22,33,14,8,14,1,-8,-8,-24,-35,-18,-30,-32,-6]
private theorem step53 : etaStage 53 row52 = row53 := by decide +kernel
private def row54 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,2,-2,-4,5,0,18,-12,6,-10,-2,-2,-15,-4,9,10,-5,-6,6,-4,10,10,4,12,-6,-8,-19,6,-24,-14,-16,12,16,14,37,22,2,14,9,-8,8,-16,-23,-22,-26,-36,-22]
private theorem step54 : etaStage 54 row53 = row54 := by decide +kernel
private def row55 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,2,-2,1,-2,14,-8,6,-6,2,-4,-11,-12,1,12,3,-2,-2,-4,6,6,8,14,-6,0,-3,-4,-16,-14,-20,-2,0,16,29,26,10,8,9,0,8,0,-15,-10,-30,-32,-26]
private theorem step55 : etaStage 55 row54 = row55 := by decide +kernel
private def row56 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,2,3,-6,12,-12,10,-6,6,0,-13,-8,-7,4,5,6,2,-12,6,2,4,18,-4,0,5,12,-26,-6,-20,-6,-14,0,31,18,14,16,3,0,16,0,1,-2,-18,-36,-22]
private theorem step56 : etaStage 56 row55 = row56 := by decide +kernel
private def row57 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,7,-4,8,-14,6,-2,6,4,-9,-10,-3,-4,-3,8,10,-8,-2,2,0,14,0,2,5,20,-10,-16,-12,-6,-18,-14,15,20,6,20,11,-6,16,8,1,14,-10,-24,-26]
private theorem step57 : etaStage 57 row56 = row57 := by decide +kernel
private def row58 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,0,10,-18,4,-6,10,4,-5,-6,-5,0,-11,0,12,0,2,-6,0,10,-4,6,7,20,-2,0,-22,2,-18,-18,1,4,8,12,15,2,10,8,9,14,6,-16,-14]
private theorem step58 : etaStage 58 row57 = row58 := by decide +kernel
private def row59 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,14,-16,0,-8,6,8,-5,-2,-1,-2,-7,-8,4,2,10,-2,-8,10,-8,2,11,22,-2,8,-6,-8,-10,-18,-3,-10,-8,14,7,6,18,2,9,22,6,0,-6]
private theorem step59 : etaStage 59 row58 = row59 := by decide +kernel
private def row60 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-12,2,-12,4,4,-1,-2,3,2,-9,-4,-4,-6,12,6,-4,2,-8,-2,7,26,0,8,2,8,-20,-10,-3,-14,-22,-2,9,-2,22,10,3,22,14,0,10]
private theorem step60 : etaStage 60 row59 = row60 := by decide +kernel
private def row61 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,6,-10,0,2,-5,2,3,6,-5,-6,0,-14,4,8,4,6,-16,-2,3,22,4,10,2,16,-4,-20,5,-14,-26,-16,-7,0,14,14,11,16,14,8,10]
private theorem step61 : etaStage 61 row60 = row61 := by decide +kernel
private def row62 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-6,2,-2,-7,-2,7,6,-1,-2,-2,-10,-4,0,6,14,-12,-10,3,18,0,14,4,16,4,-4,-5,-6,-26,-20,-21,-16,16,6,15,24,8,8,18]
private theorem step62 : etaStage 62 row61 = row62 := by decide +kernel
private def row63 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,6,0,-11,-4,3,10,-1,2,2,-12,0,-8,-2,16,-4,-6,-5,18,-4,10,8,18,4,4,11,-16,-18,-20,-25,-30,0,8,7,28,16,2,18]
private theorem step63 : etaStage 63 row62 = row63 := by decide +kernel
private def row64 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,4,-9,-8,1,6,3,2,6,-8,-2,-4,-10,8,-2,2,-1,10,-4,6,4,22,6,4,19,0,-28,-12,-25,-34,-14,-8,9,20,20,10,12]
private theorem step64 : etaStage 64 row63 = row64 := by decide +kernel
private def row65 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-5,-6,-3,4,-1,6,6,-4,2,-6,-6,0,-10,4,7,14,-12,6,0,18,10,6,19,8,-12,-22,-17,-34,-18,-22,-7,22,12,14,20]
private theorem step65 : etaStage 65 row64 = row65 := by decide +kernel
private def row66 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-2,-1,0,-3,2,10,-4,6,-2,-8,4,-18,-4,9,22,-8,-2,0,14,6,10,21,8,-4,-6,-27,-26,-18,-26,-21,6,14,6,24]
private theorem step66 : etaStage 66 row65 = row66 := by decide +kernel
private def row67 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,3,2,-7,0,6,0,6,2,-4,2,-14,-12,1,24,0,2,-8,14,2,6,25,10,-4,2,-11,-36,-10,-26,-25,-8,-2,8,16]
private theorem step67 : etaStage 67 row66 = row67 := by decide +kernel
private def row68 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,6,-5,-4,4,-4,10,2,0,6,-16,-8,-7,16,2,10,-4,6,2,2,21,14,-2,2,-3,-20,-20,-18,-25,-12,-16,-8,18]
private theorem step68 : etaStage 68 row67 = row68 := by decide +kernel
private def row69 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-1,-2,0,-6,6,6,0,10,-12,-10,-3,8,-6,12,4,10,-6,2,17,10,2,4,-3,-12,-4,-28,-17,-12,-20,-22,2]
private theorem step69 : etaStage 69 row68 = row69 := by decide +kernel
private def row70 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,2,2,-10,4,2,4,10,-8,-6,-5,12,-14,4,6,18,-2,-6,17,6,-2,8,-1,-12,4,-12,-27,-4,-20,-26,-12]
private theorem step70 : etaStage 70 row69 = row70 := by decide +kernel
private def row71 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,6,-8,0,0,0,14,-8,-2,-1,10,-10,-4,-2,20,6,-2,9,6,-6,4,3,-10,4,-4,-11,-14,-12,-26,-16]
private theorem step71 : etaStage 71 row70 = row71 := by decide +kernel
private def row72 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-4,2,-4,-2,10,-4,-2,3,14,-12,0,-10,12,8,6,13,-2,-6,0,-1,-6,6,-4,-3,2,-22,-18,-16]
private theorem step72 : etaStage 72 row71 = row72 := by decide +kernel
private def row73 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,6,-2,-6,8,-8,2,3,18,-8,-2,-6,4,0,8,21,2,-14,0,-5,-10,10,-2,-3,10,-6,-28,-8]
private theorem step73 : etaStage 73 row72 = row73 := by decide +kernel
private def row74 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,2,-4,4,-10,-2,7,18,-4,2,-8,8,-8,0,23,10,-10,-8,-5,-14,6,2,-1,10,2,-12,-18]
private theorem step74 : etaStage 74 row73 = row74 := by decide +kernel
private def row75 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,0,6,-14,-4,3,22,-4,6,-4,6,-4,-8,15,12,-2,-4,-13,-14,2,-2,3,12,2,-4,-2]
private theorem step75 : etaStage 75 row74 = row75 := by decide +kernel
private def row76 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,10,-12,-8,1,18,0,6,0,10,-6,-4,7,4,0,4,-9,-22,2,-6,-1,16,4,-4,6]
private theorem step76 : etaStage 76 row75 = row76 := by decide +kernel
private def row77 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-8,-6,-3,16,-4,10,0,14,-2,-6,11,-4,-8,6,-1,-18,-6,-6,-5,12,8,-2,6]
private theorem step77 : etaStage 77 row76 = row77 := by decide +kernel
private def row78 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-2,-1,12,-6,6,4,14,2,-2,9,0,-16,-2,1,-10,-2,-14,-5,8,4,2,8]
private theorem step78 : etaStage 78 row77 = row78 := by decide +kernel
private def row79 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,3,14,-10,4,0,18,2,2,13,-2,-12,-10,-7,-8,6,-10,-13,8,0,-2,12]
private theorem step79 : etaStage 79 row78 = row79 := by decide +kernel
private def row80 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,18,-8,0,-2,14,6,2,17,2,-14,-6,-15,-16,8,-2,-9,0,0,-6,8]
private theorem step80 : etaStage 80 row79 = row80 := by decide +kernel
private def row81 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-4,2,-6,12,2,6,17,6,-10,-8,-11,-24,0,0,-1,4,-8,-6,4]
private theorem step81 : etaStage 81 row80 = row81 := by decide +kernel
private def row82 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,6,-4,8,0,2,21,6,-6,-4,-13,-20,-8,-8,1,12,-4,-14,4]
private theorem step82 : etaStage 82 row81 = row82 := by decide +kernel
private def row83 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,0,10,-4,0,17,10,-6,0,-9,-22,-4,-16,-7,14,4,-10,-4]
private theorem step83 : etaStage 83 row82 = row83 := by decide +kernel
private def row84 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,14,-2,-4,15,6,-2,0,-5,-18,-6,-12,-15,6,6,-2,0]
private theorem step84 : etaStage 84 row83 = row84 := by decide +kernel
private def row85 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,2,-2,11,4,-6,4,-5,-14,-2,-14,-11,-2,-2,0,8]
private theorem step85 : etaStage 85 row84 = row85 := by decide +kernel
private def row86 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,2,13,0,-8,0,-1,-14,2,-10,-13,2,-10,-8,10]
private theorem step86 : etaStage 86 row85 = row86 := by decide +kernel
private def row87 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,0,17,2,-12,-2,-5,-10,2,-6,-9,0,-6,-16,2]
private theorem step87 : etaStage 87 row86 = row87 := by decide +kernel
private def row88 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,0,15,6,-10,-6,-7,-14,6,-6,-5,4,-8,-12,-6]
private theorem step88 : etaStage 88 row87 = row88 := by decide +kernel
private def row89 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,0,15,4,-6,-4,-11,-16,2,-2,-5,8,-4,-14,-2]
private theorem step89 : etaStage 89 row88 = row89 := by decide +kernel
private def row90 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,0,15,4,-8,0,-9,-20,0,-6,-1,8,0,-10,-4]
private theorem step90 : etaStage 90 row89 = row90 := by decide +kernel
private def row91 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,0,15,4,-8,-2,-5,-18,-4,-8,-5,12,0,-6,0]
private theorem step91 : etaStage 91 row90 = row91 := by decide +kernel
private def row92 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,0,15,4,-8,-2,-7,-14,-2,-12,-7,8,4,-6,4]
private theorem step92 : etaStage 92 row91 = row92 := by decide +kernel
private def row93 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,0,15,4,-8,-2,-7,-16,2,-10,-11,6,0,-2,4]
private theorem step93 : etaStage 93 row92 = row93 := by decide +kernel
private def row94 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,0,15,4,-8,-2,-7,-16,0,-6,-9,2,-2,-6,8]
private theorem step94 : etaStage 94 row93 = row94 := by decide +kernel
private def row95 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,0,15,4,-8,-2,-7,-16,0,-8,-5,4,-6,-8,4]
private theorem step95 : etaStage 95 row94 = row95 := by decide +kernel
private def row96 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,0,15,4,-8,-2,-7,-16,0,-8,-7,8,-4,-12,2]
private theorem step96 : etaStage 96 row95 = row96 := by decide +kernel
private def row97 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,0,15,4,-8,-2,-7,-16,0,-8,-7,6,0,-10,-2]
private theorem step97 : etaStage 97 row96 = row97 := by decide +kernel
private def row98 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,0,15,4,-8,-2,-7,-16,0,-8,-7,6,-2,-6,0]
private theorem step98 : etaStage 98 row97 = row98 := by decide +kernel
private def row99 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,0,15,4,-8,-2,-7,-16,0,-8,-7,6,-2,-8,4]
private theorem step99 : etaStage 99 row98 = row99 := by decide +kernel
private def row100 : List ℤ := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,0,15,4,-8,-2,-7,-16,0,-8,-7,6,-2,-8,2]
private theorem step100 : etaStage 100 row99 = row100 := by decide +kernel
theorem coefficient101 : originalA006571 101 = 2 := by
  apply of_checked_rows (i := 100) (cap := 100) (by decide) 2 [row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,row50,row51,row52,row53,row54,row55,row56,row57,row58,row59,row60,row61,row62,row63,row64,row65,row66,row67,row68,row69,row70,row71,row72,row73,row74,row75,row76,row77,row78,row79,row80,row81,row82,row83,row84,row85,row86,row87,row88,row89,row90,row91,row92,row93,row94,row95,row96,row97,row98,row99,row100]
  simp only [checkRows, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19, step20, step21, step22, step23, step24, step25, step26, step27, step28, step29, step30, step31, step32, step33, step34, step35, step36, step37, step38, step39, step40, step41, step42, step43, step44, step45, step46, step47, step48, step49, step50, step51, step52, step53, step54, step55, step56, step57, step58, step59, step60, step61, step62, step63, step64, step65, step66, step67, step68, step69, step70, step71, step72, step73, step74, step75, step76, step77, step78, step79, step80, step81, step82, step83, step84, step85, step86, step87, step88, step89, step90, step91, step92, step93, step94, step95, step96, step97, step98, step99, step100, decide_true, Bool.true_and]
  decide +kernel
end LeanMathContribution.EtaTable.Split101
#print axioms LeanMathContribution.EtaTable.Split101.coefficient101

namespace OMA.S_oeis_a366417
 theorem affineCount101 : affineCount 101 = 99 := by decide +kernel
 theorem primecase101 : A366450 101 = (LeanMathContribution.originalA006571 101 : ℚ) := by
   rw [A366450_prime (p := 101) (by decide), affineCount101,
     LeanMathContribution.EtaTable.Split101.coefficient101]
   norm_num
end OMA.S_oeis_a366417
#print axioms OMA.S_oeis_a366417.primecase101
