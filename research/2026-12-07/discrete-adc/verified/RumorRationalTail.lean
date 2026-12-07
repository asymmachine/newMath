import Mathlib.Tactic

/-!
Woomou — abstract period obstruction for A177356.

Take `c = (n : F)` for the rumor-sequence application. The tail can
start at any index `s`. No recurrence or digit-expansion hypotheses are
needed once the affine state identity and the two returns are available.
-/

namespace Woomou.A177356

variable {F : Type*} [Field F]

structure Tail (s p : ℕ) (c : F) (x ρ : ℕ → F) (z : ℕ → ℤ) : Prop where
  state : ∀ k : ℕ, s ≤ k →
    (z k : F) = (c + (k : F)) * x k + ρ k
  per_x : ∀ k : ℕ, s ≤ k → x (k + p) = x k
  per_ρ : ∀ k : ℕ, s ≤ k → ρ (k + p) = ρ k

variable {s k p : ℕ} {c : F} {x ρ : ℕ → F} {z : ℕ → ℤ}

/-- Local form: only the identities at two indices are used. -/
theorem sub_at_return
    (h₀ : (z k : F) = (c + (k : F)) * x k + ρ k)
    (h₁ : (z (k + p) : F) =
      (c + ((k + p : ℕ) : F)) * x (k + p) + ρ (k + p))
    (hx : x (k + p) = x k) (hρ : ρ (k + p) = ρ k) :
    ((z (k + p) - z k : ℤ) : F) = (p : F) * x k := by
  rw [Int.cast_sub, h₁, h₀, hx, hρ, Nat.cast_add]
  ring

theorem Tail.step (T : Tail s p c x ρ z) (hk : s ≤ k) :
    ((z (k + p) - z k : ℤ) : F) = (p : F) * x k := by
  exact sub_at_return (k := k) (p := p) (c := c) (x := x)
    (ρ := ρ) (z := z) (T.state k hk) (T.state (k + p) (by omega))
    (T.per_x k hk) (T.per_ρ k hk)

section CharZero

variable [CharZero F]

/-- Explicit reduced-fraction form. If `q*y = a` is reduced and `p*y`
is integral, then `q ∣ p`. The numerator and integral multiple are signed. -/
theorem reduced_dvd {q : ℕ} {a t : ℤ} {y : F}
    (red : Nat.Coprime a.natAbs q)
    (hq : (q : F) * y = (a : F))
    (hp : (p : F) * y = (t : F)) : q ∣ p := by
  have he : (p : F) * (a : F) = (t : F) * (q : F) := by
    calc
      (p : F) * (a : F) = (p : F) * ((q : F) * y) := by rw [hq]
      _ = ((p : F) * y) * (q : F) := by ring
      _ = (t : F) * (q : F) := by rw [hp]
  have heZ : (p : ℤ) * a = t * (q : ℤ) := by
    have hcast : (((p : ℤ) * a : ℤ) : F) =
        ((t * (q : ℤ) : ℤ) : F) := by
      push_cast <;> exact he
    exact_mod_cast hcast
  have heN : p * a.natAbs = t.natAbs * q := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs heZ
  have hd : q ∣ p * a.natAbs :=
    ⟨t.natAbs, heN.trans (Nat.mul_comm _ _)⟩
  have hd' : q ∣ p * q := ⟨p, Nat.mul_comm _ _⟩
  have hg : Nat.gcd a.natAbs q = 1 := red
  simpa [Nat.gcd_mul_left, hg] using (Nat.dvd_gcd hd hd')

/-- Canonical-denominator version, usable with either rational or real
tails: `hr` identifies the phase with the cast of a rational. -/
theorem Tail.den_dvd (T : Tail s p c x ρ z) (hk : s ≤ k)
    {r : ℚ} (hr : x k = (r : F)) : r.den ∣ p := by
  apply reduced_dvd (F := F) (p := p) (q := r.den) (a := r.num)
    (t := z (k + p) - z k) (y := (r : F)) r.reduced
  · have hn : (r.den : F) ≠ 0 := by exact_mod_cast r.den_nz
    rw [Rat.cast_def]
    field_simp [hn] <;> ring
  · simpa only [hr] using (T.step hk).symm

/-- Even for real-valued input, a positive return supplies a rational
phase whose reduced denominator divides the return length. -/
theorem Tail.rational_phase (T : Tail s p c x ρ z)
    (hp : 0 < p) (hk : s ≤ k) :
    ∃ r : ℚ, x k = (r : F) ∧ r.den ∣ p := by
  let t : ℤ := z (k + p) - z k
  have ht : (t : F) = (p : F) * x k := T.step hk
  have hp₀ : (p : F) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
  have hr : x k = (((t : ℚ) / (p : ℚ) : ℚ) : F) := by
    calc
      x k = (p : F) * x k / (p : F) := by
        field_simp [hp₀] <;> ring
      _ = (t : F) / (p : F) := by rw [← ht]
      _ = _ := by push_cast <;> rfl
  exact ⟨(t : ℚ) / (p : ℚ), hr, T.den_dvd hk hr⟩

/-- The requested contradiction. Positivity of `p` is essential here;
it was not needed for divisibility. -/
theorem no_tail_of_short_period (hp : 0 < p) (hk : s ≤ k)
    {r : ℚ} (hr : x k = (r : F)) (hshort : p < r.den) :
    ¬ Tail s p c x ρ z := by
  intro T
  have hle : r.den ≤ p := Nat.le_of_dvd hp (T.den_dvd hk hr)
  exact (not_lt_of_ge hle) hshort

end CharZero

section Ordered

variable [LinearOrder F] [IsStrictOrderedRing F]

/-- Alternative obstruction: the `p` interior phases of a full period
cannot all be distinct. No rational phase witness is needed. -/
theorem Tail.not_injective_interior_block (T : Tail s p c x ρ z)
    (hp : 0 < p)
    (hi : ∀ i : Fin p, 0 < x (s + i.val) ∧ x (s + i.val) < 1) :
    ¬ Function.Injective (fun i : Fin p => x (s + i.val)) := by
  intro hinj
  let d (i : Fin p) : ℤ := z (s + i.val + p) - z (s + i.val)
  have ht (i : Fin p) : (d i : F) = (p : F) * x (s + i.val) :=
    T.step (k := s + i.val) (by omega)
  have hpF : 0 < (p : F) := by exact_mod_cast hp
  have bounds (i : Fin p) : 0 < d i ∧ d i < (p : ℤ) := by
    have hl : 0 < (d i : F) := by
      rw [ht i]
      exact mul_pos hpF (hi i).1
    have hu : (d i : F) < ((p : ℤ) : F) := by
      rw [ht i]
      simpa using mul_lt_mul_of_pos_left (hi i).2 hpF
    constructor
    · exact_mod_cast hl
    · exact_mod_cast hu
  let f : Fin p → Fin (p - 1) := fun i =>
    ⟨(d i - 1).toNat, by
      obtain ⟨hl, hu⟩ := bounds i
      omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hv : (d i - 1).toNat = (d j - 1).toNat :=
      congrArg (fun u : Fin (p - 1) => u.val) hij
    have he : d i = d j := by
      have hl := (bounds i).1
      have hl' := (bounds j).1
      omega
    apply hinj
    change x (s + i.val) = x (s + j.val)
    apply mul_left_cancel₀ hpF.ne'
    calc
      (p : F) * x (s + i.val) = (d i : F) := (ht i).symm
      _ = (d j : F) := congrArg (fun a : ℤ => (a : F)) he
      _ = _ := ht j
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hc
  omega

end Ordered

end Woomou.A177356

#print axioms Woomou.A177356.no_tail_of_short_period
