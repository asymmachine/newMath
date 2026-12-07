import Mathlib.Tactic

/-!
# Woomou — repeated zero coefficients for A177356

The auxiliary value `r b 0 = 0` gives `r b 1 = 1` by the same
recursion used at all later indices. The block positions use only
indices `1, ..., h`.
-/

namespace Woomou.A177356

def r (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => r b k + b ^ r b k

@[simp] theorem r_one (b : ℕ) : r b 1 = 1 := by
  simp [r]

theorem r_succ (b k : ℕ) :
    r b (k + 1) = r b k + b ^ r b k := rfl

theorem r_strictMono {b : ℕ} (hb : 2 ≤ b) : StrictMono (r b) := by
  apply strictMono_nat_of_lt_succ
  intro k
  change r b k < r b k + b ^ r b k
  have hb0 : 0 < b := by omega
  have hp : 0 < b ^ r b k := pow_pos hb0 _
  omega

private theorem split_power {α : Type*} [Monoid α] (a : α)
    {u v : ℕ} (huv : u ≤ v) :
    a ^ v = a ^ u * a ^ (v - u) := by
  have e : v = u + (v - u) := by omega
  calc
    a ^ v = a ^ (u + (v - u)) := congrArg (fun k : ℕ => a ^ k) e
    _ = _ := pow_add a u (v - u)

/-- Keep the quotient witnessing the congruence: it is also useful
    for constructing the quotient of the endpoint coefficient. -/
theorem r_witness {b j h : ℕ} (hb : 2 ≤ b) (hj : j ≤ h) :
    ∃ t : ℕ, r b h = r b j + b ^ r b j * t := by
  induction h, hj using Nat.le_induction with
  | base =>
      exact ⟨0, by simp⟩
  | succ k hjk ih =>
      obtain ⟨t, ht⟩ := ih
      have hf := split_power b ((r_strictMono hb).monotone hjk)
      refine ⟨t + b ^ (r b k - r b j), ?_⟩
      calc
        r b (k + 1) = r b k + b ^ r b k := r_succ b k
        _ = (r b j + b ^ r b j * t) +
              (b ^ r b j * b ^ (r b k - r b j)) :=
            congrArg₂ Nat.add ht hf
        _ = _ := by ring

theorem r_modEq {b j h : ℕ} (hb : 2 ≤ b) (hj : j ≤ h) :
    Nat.ModEq (b ^ r b j) (r b h) (r b j) := by
  obtain ⟨t, ht⟩ := r_witness hb hj
  have hz : (b ^ r b j * t) % (b ^ r b j) = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨t, rfl⟩
  change r b h % (b ^ r b j) = r b j % (b ^ r b j)
  rw [ht, Nat.add_mod, hz] <;> simp

/-- Integer coefficient: no size or sign hypothesis on `M`. -/
theorem coeff_int {b j h : ℕ} {M : ℤ} (hb : 2 ≤ b) (hj : j ≤ h)
    (hM : (b : ℤ) ^ r b h ∣ M) :
    (b : ℤ) ^ r b h ∣
      (M - (r b h : ℤ) + (r b j : ℤ)) *
        (b : ℤ) ^ (r b h - r b j) := by
  obtain ⟨t, ht⟩ := r_witness hb hj
  have htZ : (r b h : ℤ) =
      (r b j : ℤ) + (b : ℤ) ^ r b j * (t : ℤ) := by
    exact_mod_cast ht
  have hf := split_power (b : ℤ) ((r_strictMono hb).monotone hj)
  obtain ⟨q, hq⟩ := hM
  refine ⟨q * (b : ℤ) ^ (r b h - r b j) - (t : ℤ), ?_⟩
  rw [hq, htZ, hf]
  ring

/-- Natural coefficient for a block starting at `M - r b h`. -/
theorem coeff_nat {b j h M : ℕ} (hb : 2 ≤ b) (hj : j ≤ h)
    (hfit : r b h ≤ M) (hM : b ^ r b h ∣ M) :
    b ^ r b h ∣
      (M - r b h + r b j) * b ^ (r b h - r b j) := by
  have hMZ : (b : ℤ) ^ r b h ∣ (M : ℤ) := by
    exact_mod_cast hM
  have hz := coeff_int hb hj hMZ
  have hsub : ((M - r b h : ℕ) : ℤ) = (M : ℤ) - (r b h : ℤ) :=
    Nat.cast_sub hfit
  rw [← hsub] at hz
  exact_mod_cast hz

def position (b : ℕ) {h : ℕ} (i : Fin h) : ℕ :=
  r b (i.val + 1)

/-- The `h` specified positions, their bounds and distinctness,
    their congruences, and the divisibility of their coefficients. -/
theorem finite_core {b : ℕ} (hb : 2 ≤ b) (h : ℕ) :
    StrictMono (fun i : Fin h => position b i) ∧
    ∀ i : Fin h,
      1 ≤ position b i ∧
      position b i ≤ r b h ∧
      Nat.ModEq (b ^ position b i) (r b h) (position b i) ∧
      (∀ M : ℤ, (b : ℤ) ^ r b h ∣ M →
        (b : ℤ) ^ r b h ∣
          (M - (r b h : ℤ) + (position b i : ℤ)) *
            (b : ℤ) ^ (r b h - position b i)) ∧
      (∀ M : ℕ, r b h ≤ M → b ^ r b h ∣ M →
        b ^ r b h ∣
          (M - r b h + position b i) * b ^ (r b h - position b i)) := by
  have hs := r_strictMono hb
  constructor
  · intro i j hij
    exact hs (Nat.succ_lt_succ (show i.val < j.val from hij))
  · intro i
    have hi : i.val + 1 ≤ h := i.isLt
    have hone : 1 ≤ i.val + 1 := by omega
    have hp : 1 ≤ position b i := by
      simpa only [position, r_one] using hs.monotone hone
    exact ⟨hp, hs.monotone hi, r_modEq hb hi,
      fun _ hM => coeff_int hb hi hM,
      fun _ hfit hM => coeff_nat hb hi hfit hM⟩

end Woomou.A177356

#print axioms Woomou.A177356.finite_core
