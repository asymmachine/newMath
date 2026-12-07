-- TauCeti/GroupTheory/TorsionDetection.lean
import Mathlib.Tactic

namespace TauCeti.TorsionDetection

section Groups

variable {G Q : Type*} [Group G] [Group Q]

def AvoidsTorsion (H : Subgroup G) : Prop :=
  ∀ ⦃x : G⦄, x ∈ H → IsOfFinOrder x → x = 1

private theorem finiteOrder_of_power {x : G} {d : ℕ}
    (hd : 0 < d) (hx : x ^ d = 1) : IsOfFinOrder x :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨d, by omega, hx⟩

theorem detect_power (f : G →* Q) (h : AvoidsTorsion f.ker)
    {x : G} (hx : IsOfFinOrder x) (n : ℕ) :
    (f x) ^ n = 1 ↔ x ^ n = 1 := by
  constructor
  · intro he
    have hm : x ^ n ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_pow, he]
    apply h hm
    apply finiteOrder_of_power hx.orderOf_pos
    rw [← pow_mul, Nat.mul_comm n (orderOf x), pow_mul,
      pow_orderOf_eq_one, one_pow]
  · intro he
    rw [← map_pow, he, map_one]

theorem detect_order (f : G →* Q) (h : AvoidsTorsion f.ker)
    {x : G} (hx : IsOfFinOrder x) : orderOf (f x) = orderOf x := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one
      ((detect_power f h hx _).2 (pow_orderOf_eq_one x))
  · exact orderOf_dvd_of_pow_eq_one
      ((detect_power f h hx _).1 (pow_orderOf_eq_one (f x)))

theorem eq_of_finiteOrder_div (f : G →* Q) (h : AvoidsTorsion f.ker)
    {x y : G} (he : f x = f y) (hd : IsOfFinOrder (x / y)) : x = y := by
  have hm : x / y ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_div, div_eq_one]
    exact he
  exact div_eq_one.mp (h hm hd)

theorem subgroup_injective (f : G →* Q) (h : AvoidsTorsion f.ker)
    (S : Subgroup G) (hS : ∀ s : S, IsOfFinOrder (s : G)) :
    Function.Injective (f.comp S.subtype) := by
  intro x y he
  change f (x : G) = f (y : G) at he
  exact Subtype.ext (eq_of_finiteOrder_div f h he (hS (x / y)))

private theorem exponent_dvd_of_law {e : ℕ} (he : ∀ g : G, g ^ e = 1) :
    Monoid.exponent G ∣ e := by
  exact?

theorem subgroup_exponent_dvd (f : G →* Q) (h : AvoidsTorsion f.ker)
    (S : Subgroup G) (hS : ∀ s : S, IsOfFinOrder (s : G))
    {e : ℕ} (he : ∀ s : S, (f (s : G)) ^ e = 1) :
    Monoid.exponent S ∣ e := by
  apply exponent_dvd_of_law
  intro s
  apply Subtype.ext
  exact (detect_power f h (hS s) e).1 (he s)

end Groups

section AbelianSource

variable {A Q : Type*} [CommGroup A] [Group Q]

theorem avoids_of_free (H : Subgroup A) (hH : IsMulTorsionFree H) :
    AvoidsTorsion H := by
  intro x hx ht
  have ht' : IsOfFinOrder (⟨x, hx⟩ : H) :=
    Submonoid.isOfFinOrder_coe.mp ht
  have he : (⟨x, hx⟩ : H) = 1 := by
    by_contra hn
    exact isMulTorsionFree_iff_not_isOfFinOrder.mp hH hn ht'
  exact Subgroup.mk_eq_one.mp he

def torsionHom (f : A →* Q) : CommGroup.torsion A →* Q :=
  f.comp (CommGroup.torsion A).subtype

theorem torsionHom_injective (f : A →* Q) (h : AvoidsTorsion f.ker) :
    Function.Injective (torsionHom f) :=
  subgroup_injective f h (CommGroup.torsion A)
    (fun s => (CommGroup.mem_torsion _).mp s.property)

theorem exponent_bounds [Finite Q] (f : A →* Q) (h : AvoidsTorsion f.ker) :
    Monoid.exponent (CommGroup.torsion A) ∣ Monoid.exponent Q ∧
      Monoid.exponent Q ∣ Nat.card Q := by
  constructor
  · apply subgroup_exponent_dvd f h (CommGroup.torsion A)
      (fun s => (CommGroup.mem_torsion _).mp s.property)
    intro s
    exact Monoid.pow_exponent_eq_one _
  · apply exponent_dvd_of_law
    classical
    letI := Fintype.ofFinite Q
    intro q
    rw [Nat.card_eq_fintype_card]
    exact pow_card_eq_one q

theorem unique_lift_iff (f : A →* Q) (h : AvoidsTorsion f.ker)
    (a : A) {d : ℕ} (hd : 0 < d) (ha : (f a) ^ d = 1) :
    (∃! t : CommGroup.torsion A, torsionHom f t = f a) ↔
      ∃ k : f.ker, (k : A) ^ d = a ^ d := by
  constructor
  · rintro ⟨t, ht, _⟩
    change f (t : A) = f a at ht
    have htd : (t : A) ^ d = 1 :=
      (detect_power f h ((CommGroup.mem_torsion _).mp t.property) d).1
        (by rw [ht, ha])
    have hm : a / (t : A) ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_div, div_eq_one]
      exact ht.symm
    refine ⟨⟨a / (t : A), hm⟩, ?_⟩
    change (a / (t : A)) ^ d = a ^ d
    rw [div_pow, htd, div_one]
  · rintro ⟨k, hk⟩
    have hp : (a / (k : A)) ^ d = 1 := by
      rw [div_pow, div_eq_one]
      exact hk.symm
    let t : CommGroup.torsion A :=
      ⟨a / (k : A), (CommGroup.mem_torsion _).mpr (finiteOrder_of_power hd hp)⟩
    have ht : torsionHom f t = f a := by
      change f (a / (k : A)) = f a
      rw [map_div, MonoidHom.mem_ker.mp k.property, div_one]
    exact ⟨t, ht, fun u hu => torsionHom_injective f h (hu.trans ht.symm)⟩

theorem avoids_quotient_kernel (H : Subgroup A) (hH : IsMulTorsionFree H) :
    AvoidsTorsion (QuotientGroup.mk' H).ker := by
  have hk : (QuotientGroup.mk' H).ker = H := by exact?
  rw [hk]
  exact avoids_of_free H hH

-- Finiteness of A/H is the finite-index hypothesis; Nat.card (A ⧸ H)
-- is the subgroup index. The hom in the conclusion is the quotient map
-- restricted to torsion, not a noncanonical injection of finite types.
theorem quotient_detection (H : Subgroup A) [Finite (A ⧸ H)]
    (hH : IsMulTorsionFree H) :
    Function.Injective (torsionHom (QuotientGroup.mk' H)) ∧
      Monoid.exponent (CommGroup.torsion A) ∣ Monoid.exponent (A ⧸ H) ∧
      Monoid.exponent (A ⧸ H) ∣ Nat.card (A ⧸ H) := by
  have h := avoids_quotient_kernel H hH
  exact ⟨torsionHom_injective _ h, exponent_bounds _ h⟩

end AbelianSource

end TauCeti.TorsionDetection
