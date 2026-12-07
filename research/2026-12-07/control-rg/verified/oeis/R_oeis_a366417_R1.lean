import OMAStatements.S_oeis_a366417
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

namespace OMA.R_oeis_a366417_R1

open OMA.S_oeis_a366417
open scoped BigOperators

def H1 : Prop :=
  let originalA006571 (m : ℕ) : ℤ :=
    if m = 0 then 0 else
      PowerSeries.coeff (m - 1)
        (∏ k ∈ Finset.range m,
          (1 - PowerSeries.X ^ (k + 1)) ^ 2 * (1 - PowerSeries.X ^ (11 * (k + 1))) ^ 2 :
            PowerSeries ℤ)
  ∀ p : ℕ, ∀ hp : p.Prime,
    letI : NeZero p := ⟨hp.ne_zero⟩
    (originalA006571 p : ℚ) = (p : ℚ) - (((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun z => z.1 ^ 3 - z.1 ^ 2 - z.2 ^ 2 - z.2 = 0)).card : ℚ)

def H2 : Prop :=
  let originalA006571 (m : ℕ) : ℤ :=
    if m = 0 then 0 else
      PowerSeries.coeff (m - 1)
        (∏ k ∈ Finset.range m,
          (1 - PowerSeries.X ^ (k + 1)) ^ 2 * (1 - PowerSeries.X ^ (11 * (k + 1))) ^ 2 :
            PowerSeries ℤ)
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    originalA006571 (a * b) = originalA006571 a * originalA006571 b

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

theorem local_weight_factor {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] (p : ℕ) (hcard : Fintype.card α = p * p) :
    (∑ x : α, if P x then (1 : ℤ) - p else 1) =
      (p : ℤ) * ((p : ℤ) - ((Finset.univ.filter P).card : ℤ)) := by
  rw [weighted_count, Finset.card_univ, hcard]
  push_cast
  ring

theorem sum_crt_residuePair_weights
    {R : Type*} [NonUnitalNonAssocSemiring R]
    {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)] (h : m.Coprime n)
    (weightM : ZMod m × ZMod m → R) (weightN : ZMod n × ZMod n → R) :
    (∑ z : ZMod (m * n) × ZMod (m * n),
      weightM (ZMod.cast z.1, ZMod.cast z.2) *
      weightN (ZMod.cast z.1, ZMod.cast z.2)) =
    (∑ a : ZMod m × ZMod m, weightM a) *
    (∑ b : ZMod n × ZMod n, weightN b) := by
  let e := (ZMod.chineseRemainder h).toEquiv
  let r :
      ((ZMod m × ZMod n) × (ZMod m × ZMod n)) ≃
        ((ZMod m × ZMod m) × (ZMod n × ZMod n)) :=
    { toFun := fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))
      invFun := fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))
      left_inv := by
        rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
        rfl
      right_inv := by
        rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩
        rfl }
  let E : (ZMod (m * n) × ZMod (m * n)) ≃
      ((ZMod m × ZMod m) × (ZMod n × ZMod n)) :=
    (e.prodCongr e).trans r
  have hE (z : ZMod (m * n) × ZMod (m * n)) :
      E z =
        (((ZMod.cast z.1 : ZMod m), (ZMod.cast z.2 : ZMod m)),
         ((ZMod.cast z.1 : ZMod n), (ZMod.cast z.2 : ZMod n))) := by
    let c := ZMod.castHom
      (show m.lcm n ∣ m * n by simp [Nat.lcm_dvd_iff]) (ZMod m × ZMod n)
    change (((c z.1).1, (c z.2).1), ((c z.1).2, (c z.2).2)) = _
    simp only [c, ZMod.castHom_apply, Prod.fst_zmod_cast, Prod.snd_zmod_cast]
  let W : (ZMod m × ZMod m) × (ZMod n × ZMod n) → R :=
    fun t => weightM t.1 * weightN t.2
  calc
    _ = ∑ t : (ZMod m × ZMod m) × (ZMod n × ZMod n), W t := by
      simpa only [W, hE] using (E.sum_comp W)
    _ = ∑ a : ZMod m × ZMod m, ∑ b : ZMod n × ZMod n,
          weightM a * weightN b := by
      rw [Fintype.sum_prod_type]
    _ = _ := (Fintype.sum_mul_sum weightM weightN).symm

theorem sum_icc_one_eq_sum_residues {R : Type*} [AddCommMonoid R]
    (m : ℕ) [NeZero m] (h : ZMod m → R) :
    (∑ x ∈ Finset.Icc 1 m, h (x : ZMod m)) = ∑ z : ZMod m, h z := by
  let e₀ : (↥(Finset.Icc 1 m)) ≃ Fin m :=
    { toFun := fun x => ⟨x.1 - 1, by
        have hx := Finset.mem_Icc.mp x.2
        omega⟩
      invFun := fun x => ⟨x.1 + 1, by simp only [Finset.mem_Icc]; omega⟩
      left_inv := by
        intro x
        apply Subtype.ext
        have hx := Finset.mem_Icc.mp x.2
        dsimp
        omega
      right_inv := by
        intro x
        apply Fin.ext
        simp }
  let e : (↥(Finset.Icc 1 m)) ≃ ZMod m :=
    e₀.trans ((ZMod.finEquiv m).toEquiv.trans (Equiv.addRight 1))
  have he (x : ↥(Finset.Icc 1 m)) : e x = (x.1 : ZMod m) := by
    have hv (i : Fin m) : (ZMod.finEquiv m i).val = i.val := by
      cases m with
      | zero => exact Fin.elim0 i
      | succ m => rfl
    have hi : ZMod.finEquiv m (e₀ x) = ((x.1 - 1 : ℕ) : ZMod m) := by
      have hh := ZMod.natCast_zmod_val (ZMod.finEquiv m (e₀ x))
      rw [hv] at hh
      exact hh.symm
    change ZMod.finEquiv m (e₀ x) + 1 = (x.1 : ZMod m)
    rw [hi]
    have hx := Nat.sub_add_cancel (Finset.mem_Icc.mp x.2).1
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (fun n : ℕ => (n : ZMod m)) hx
  rw [← Finset.sum_coe_sort]
  simpa only [he] using e.sum_comp h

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

theorem natCast_dvd_iff_dvd_natAbs (p : ℕ) (z : ℤ) :
    (p : ℤ) ∣ z ↔ p ∣ z.natAbs := by
  cases z with
  | ofNat m =>
      change (p : ℤ) ∣ (m : ℤ) ↔ p ∣ m
      rw [Int.natCast_dvd_natCast]
  | negSucc m =>
      change (p : ℤ) ∣ -(m.succ : ℤ) ↔ p ∣ m.succ
      rw [dvd_neg, Int.natCast_dvd_natCast]

theorem primeFactors_intGcd_eq_filter (z : ℤ) (n : ℕ) (hn : 0 < n) :
    (Int.gcd z (n : ℤ)).primeFactors =
      n.primeFactors.filter (fun (p : ℕ) => (p : ℤ) ∣ z) := by
  rw [Int.gcd_def]
  change (Nat.gcd z.natAbs n).primeFactors = _
  rw [primeFactors_natGcd_eq_filter z.natAbs n hn]
  ext p
  simp only [Finset.mem_filter, natCast_dvd_iff_dvd_natAbs]

theorem gcdWeight_eq_prod_ite (z : ℤ) (n : ℕ) (hn : 0 < n) :
    (∏ p ∈ (Int.gcd z (n : ℤ)).primeFactors, (1 - (p : ℤ))) =
      ∏ p ∈ n.primeFactors, (if (p : ℤ) ∣ z then 1 - (p : ℤ) else 1) := by
  rw [primeFactors_intGcd_eq_filter z n hn, Finset.prod_filter]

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

theorem A023900_intGcd_mul (z : ℤ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    A023900 (Int.gcd z ((m * n : ℕ) : ℤ)) =
      A023900 (Int.gcd z (m : ℤ)) * A023900 (Int.gcd z (n : ℤ)) := by
  unfold A023900
  rw [gcdWeight_eq_prod_ite z (m * n) (Nat.mul_pos hm hn),
      gcdWeight_eq_prod_ite z m hm, gcdWeight_eq_prod_ite z n hn,
      h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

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

theorem sum_A023900_intGcd_crt
    {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)] (h : m.Coprime n)
    (F : (ZMod (m * n) × ZMod (m * n)) → ℤ)
    (G : (ZMod m × ZMod m) → ℤ) (H : (ZMod n × ZMod n) → ℤ)
    (hM : ∀ t, (m : ℤ) ∣ F t - G (ZMod.cast t.1, ZMod.cast t.2))
    (hN : ∀ t, (n : ℤ) ∣ F t - H (ZMod.cast t.1, ZMod.cast t.2)) :
    (∑ t : (ZMod (m * n) × ZMod (m * n)),
      A023900 (Int.gcd (F t) ((m * n : ℕ) : ℤ))) =
    (∑ a : (ZMod m × ZMod m), A023900 (Int.gcd (G a) (m : ℤ))) *
    (∑ b : (ZMod n × ZMod n), A023900 (Int.gcd (H b) (n : ℤ))) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let wm : (ZMod m × ZMod m) → ℤ := fun a => A023900 (Int.gcd (G a) (m : ℤ))
  let wn : (ZMod n × ZMod n) → ℤ := fun b => A023900 (Int.gcd (H b) (n : ℤ))
  calc
    _ = ∑ t : (ZMod (m * n) × ZMod (m * n)),
          wm (ZMod.cast t.1, ZMod.cast t.2) *
          wn (ZMod.cast t.1, ZMod.cast t.2) := by
      apply Finset.sum_congr rfl
      intro t _
      dsimp only [wm, wn]
      rw [A023900_intGcd_mul (F t) hm hn h,
          A023900_intGcd_congr hm (hM t), A023900_intGcd_congr hn (hN t)]
    _ = _ := sum_crt_residuePair_weights h wm wn

theorem arithmetic_facts :
    (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n →
      A366450 (m * n) = A366450 m * A366450 n) ∧
    (∀ p : ℕ, ∀ hp : p.Prime,
      letI : NeZero p := ⟨hp.ne_zero⟩
      A366450 p = (p : ℚ) - (((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun z => z.1 ^ 3 - z.1 ^ 2 - z.2 ^ 2 - z.2 = 0)).card : ℚ)) := by
  let liftPolynomial {k : ℕ} (z : (ZMod k × ZMod k)) : ℤ :=
    f (ZMod.cast z.1 : ℤ) (ZMod.cast z.2 : ℤ)
  let residueWeight (k : ℕ) (z : (ZMod k × ZMod k)) : ℤ :=
    A023900 (Int.gcd (liftPolynomial z) (k : ℤ))
  have liftPolynomial_congr {m n : ℕ} (z : (ZMod n × ZMod n)) :
      (m : ℤ) ∣ liftPolynomial z -
        liftPolynomial ((ZMod.cast z.1 : ZMod m), (ZMod.cast z.2 : ZMod m)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    simp [liftPolynomial, f, ZMod.intCast_cast]
  have residueWeight_natCast (k : ℕ) (hk : 0 < k) (x y : ℕ) :
      A023900 (Int.gcd (f x y) (k : ℤ)) = residueWeight k (x, y) := by
    apply A023900_intGcd_congr hk
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp
    simp [liftPolynomial, f, ZMod.intCast_cast]
  have A366450_eq_residue_sum (m : ℕ) [NeZero m] :
      A366450 m = (1 / (m : ℚ)) * ∑ z : (ZMod m × ZMod m), (residueWeight m z : ℚ) := by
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
  have A366450_mul_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
      (h : m.Coprime n) : A366450 (m * n) = A366450 m * A366450 n := by
    haveI : NeZero m := ⟨hm.ne'⟩
    haveI : NeZero n := ⟨hn.ne'⟩
    haveI : NeZero (m * n) := ⟨mul_ne_zero hm.ne' hn.ne'⟩
    have hsum : (∑ t : (ZMod (m * n) × ZMod (m * n)), residueWeight (m * n) t) =
        (∑ a : (ZMod m × ZMod m), residueWeight m a) *
        (∑ b : (ZMod n × ZMod n), residueWeight n b) :=
      sum_A023900_intGcd_crt h liftPolynomial liftPolynomial liftPolynomial
        (fun t => liftPolynomial_congr t) (fun t => liftPolynomial_congr t)
    have hq : (∑ t : (ZMod (m * n) × ZMod (m * n)), (residueWeight (m * n) t : ℚ)) =
        (∑ a : (ZMod m × ZMod m), (residueWeight m a : ℚ)) *
        (∑ b : (ZMod n × ZMod n), (residueWeight n b : ℚ)) := by
      exact_mod_cast hsum
    rw [A366450_eq_residue_sum, A366450_eq_residue_sum, A366450_eq_residue_sum, hq]
    push_cast
    ring
  let affineCount (p : ℕ) [NeZero p] : ℕ :=
    ((Finset.univ : Finset ((ZMod p × ZMod p))).filter
      (fun z => z.1 ^ 3 - z.1 ^ 2 - z.2 ^ 2 - z.2 = 0)).card
  have residueWeight_prime {p : ℕ} (hp : p.Prime) (z : (ZMod p × ZMod p)) :
      residueWeight p z =
        if z.1 ^ 3 - z.1 ^ 2 - z.2 ^ 2 - z.2 = 0 then 1 - (p : ℤ) else 1 := by
    change A023900 (Int.gcd (liftPolynomial z) (p : ℤ)) = _
    unfold A023900
    rw [gcdWeight_eq_prod_ite (liftPolynomial z) p hp.pos, hp.primeFactors,
      Finset.prod_singleton]
    have he : (p : ℤ) ∣ liftPolynomial z ↔ z.1 ^ 3 - z.1 ^ 2 - z.2 ^ 2 - z.2 = 0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [liftPolynomial, f, ZMod.intCast_cast]
    simp only [he]
  have A366450_prime {p : ℕ} (hp : p.Prime) :
      letI : NeZero p := ⟨hp.ne_zero⟩
      A366450 p = (p : ℚ) - affineCount p := by
    haveI : NeZero p := ⟨hp.ne_zero⟩
    have hs : (∑ z : (ZMod p × ZMod p), residueWeight p z) =
        (p : ℤ) * ((p : ℤ) - affineCount p) := by
      simp_rw [residueWeight_prime hp]
      exact local_weight_factor _ p (by simp)
    have hq : (∑ z : (ZMod p × ZMod p), (residueWeight p z : ℚ)) =
        (p : ℚ) * ((p : ℚ) - affineCount p) := by exact_mod_cast hs
    rw [A366450_eq_residue_sum, hq]
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp [hpq]
  exact ⟨fun m n hm hn h => A366450_mul_coprime hm hn h,
         fun p hp => A366450_prime hp⟩

section

variable {α : Type*} [Mul α] {f g : ℕ → α}

theorem eq_prime_product
    (h_one : f 1 = g 1)
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b)) (hg : (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b))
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

theorem eq_on_squarefree
    (h_one : f 1 = g 1)
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b)) (hg : (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b))
    {m : ℕ} (hsq : Squarefree m) : f m = g m := by
  have hs : ∀ p ∈ m.primeFactors, Nat.Prime p := by
    intro p hp
    exact ((Nat.mem_primeFactors_of_ne_zero hsq.ne_zero).1 hp).1
  simpa only [Nat.prod_primeFactors_of_squarefree hsq] using
    (eq_prime_product h_one h_prime hf hg m.primeFactors hs)

theorem eq_on_pos_squarefree_iff
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b)) (hg : (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b)) :
    (∀ m : ℕ, 0 < m → Squarefree m → f m = g m) ↔ f 1 = g 1 := by
  constructor
  · intro h
    exact h 1 Nat.zero_lt_one squarefree_one
  · intro h_one m _ hsq
    exact eq_on_squarefree h_one h_prime hf hg hsq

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

theorem eq_nth_squarefree
    (h_one : f 1 = g 1)
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b)) (hg : (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b))
    (n : ℕ) :
    f (Nat.nth (Squarefree : ℕ → Prop) (n - 1)) =
      g (Nat.nth (Squarefree : ℕ → Prop) (n - 1)) := by
  obtain ⟨hpos, hsq⟩ := nth_squarefree_spec (n - 1)
  exact (eq_on_pos_squarefree_iff h_prime hf hg).2 h_one _ hpos hsq

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366417.main := by
  intro htrace hmul
  let originalA006571 (m : ℕ) : ℤ :=
    if m = 0 then 0 else
      PowerSeries.coeff (m - 1)
        (∏ k ∈ Finset.range m,
          (1 - PowerSeries.X ^ (k + 1)) ^ 2 * (1 - PowerSeries.X ^ (11 * (k + 1))) ^ 2 :
            PowerSeries ℤ)
  obtain ⟨hmulA, hprimeA⟩ := arithmetic_facts
  have agree (n : ℕ) :
      (originalA006571 (Nat.nth Squarefree (n - 1)) : ℚ) =
        A366450 (Nat.nth Squarefree (n - 1)) := by
    have hone : (originalA006571 1 : ℚ) = A366450 1 := by
      norm_num [originalA006571, A366450, T, A023900, f,
        PowerSeries.coeff_zero_eq_constantCoeff]
    refine eq_nth_squarefree
      (f := fun m => (originalA006571 m : ℚ)) (g := A366450) hone ?_ ?_ ?_ n
    · intro p hp
      exact (htrace p hp).trans (hprimeA p hp).symm
    · intro a b ha hb hab
      change (originalA006571 (a * b) : ℚ) =
        (originalA006571 a : ℚ) * (originalA006571 b : ℚ)
      exact_mod_cast hmul a b ha hb hab
    · exact hmulA
  first
  | exact agree
  | intro n
    intros
    first
    | exact agree n
    | exact (agree n).symm

end OMA.R_oeis_a366417_R1
