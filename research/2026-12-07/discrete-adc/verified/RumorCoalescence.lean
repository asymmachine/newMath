import Mathlib.Tactic

/-!
# Woomou's three-step reachable-set bound for A177356

At a binary window ending at a multiple M of 8, the endpoint modulo 8
is twice the middle quotient digit.
-/

namespace Woomou

def threeStep (M x : ℕ) : ℕ :=
  let u := (2 * x) % (M - 2)
  let v := (2 * u) % (M - 1)
  (2 * v) % M

private theorem mod8_shift (r t : ℕ) :
    (r + 8 * t) % 8 = r % 8 := by
  have hz : (8 * t) % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨t, rfl⟩
  rw [Nat.add_mod, hz] <;> simp

/-- The middle quotient is a binary digit and determines the endpoint mod 8. -/
theorem threeStep_digit (M x : ℕ) (hM : 8 ≤ M) (h8 : 8 ∣ M) :
    let u := (2 * x) % (M - 2)
    let d := (2 * u) / (M - 1)
    d < 2 ∧ threeStep M x % 8 = 2 * d := by
  -- This parametrization keeps both predecessor moduli subtraction-free.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, M = 8 * k + 8 := by
    obtain ⟨q, hq⟩ := h8
    exact ⟨q - 1, by omega⟩
  have hA : M - 2 = 8 * k + 6 := by omega
  have hB : M - 1 = 8 * k + 7 := by omega

  let u := (2 * x) % (M - 2)
  let v := (2 * u) % (M - 1)
  let w := (2 * v) % M
  let a := (2 * x) / (M - 2)
  let d := (2 * u) / (M - 1)
  let c := (2 * v) / M
  change d < 2 ∧ w % 8 = 2 * d

  have hult : u < M - 2 :=
    Nat.mod_lt _ (by omega : 0 < M - 2)
  have hd : d < 2 := by
    change (2 * u) / (M - 1) < 2
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < M - 1)).2
    omega
  have hsmall : 2 * d < 8 := by omega

  have hu : u + (M - 2) * a = 2 * x :=
    Nat.mod_add_div (2 * x) (M - 2)
  have hv : v + (M - 1) * d = 2 * u :=
    Nat.mod_add_div (2 * u) (M - 1)
  have hw : w + M * c = 2 * v :=
    Nat.mod_add_div (2 * v) M

  -- Exact telescoping, with the quotient terms on the left in ℕ.
  have htel :
      w + M * c + 2 * ((M - 1) * d) + 4 * ((M - 2) * a) =
        8 * x := by
    calc
      w + M * c + 2 * ((M - 1) * d) + 4 * ((M - 2) * a)
          = 2 * (v + (M - 1) * d) + 4 * ((M - 2) * a) := by
              rw [hw] <;> ring
      _ = 4 * (u + (M - 2) * a) := by rw [hv] <;> ring
      _ = 8 * x := by rw [hu] <;> ring

  -- Adding 2*d completes the middle coefficient 2*(M-1) to 2*M.
  let P := (k + 1) * c + (2 * k + 2) * d + (4 * k + 3) * a
  have hbal : w + 8 * P = 8 * x + 2 * d := by
    calc
      w + 8 * P =
          (w + M * c + 2 * ((M - 1) * d) + 4 * ((M - 2) * a)) +
            2 * d := by
              dsimp only [P]
              rw [hA, hB, hk] <;> ring
      _ = 8 * x + 2 * d := by rw [htel]

  refine ⟨hd, ?_⟩
  calc
    w % 8 = (w + 8 * P) % 8 := (mod8_shift w P).symm
    _ = (2 * d + 8 * x) % 8 := by
      rw [hbal, Nat.add_comm (8 * x) (2 * d)]
    _ = (2 * d) % 8 := mod8_shift (2 * d) x
    _ = 2 * d := Nat.mod_eq_of_lt hsmall

theorem threeStep_mod_eight (M x : ℕ) (hM : 8 ≤ M) (h8 : 8 ∣ M) :
    threeStep M x % 8 = 0 ∨ threeStep M x % 8 = 2 := by
  obtain ⟨hd, hw⟩ := threeStep_digit M x hM h8
  omega

/-- The requested normalized-input formulation. -/
theorem reachable_mod_eight (M x : ℕ) (hM : 8 ≤ M) (h8 : 8 ∣ M)
    (_hx : x < M - 3) :
    let u := (2 * x) % (M - 2)
    let v := (2 * u) % (M - 1)
    let w := (2 * v) % M
    w % 8 = 0 ∨ w % 8 = 2 :=
  threeStep_mod_eight M x hM h8

/-- Any finite input set has at most M/4 distinct three-step endpoints. -/
theorem threeStep_image_card_le (M : ℕ) (s : Finset ℕ)
    (hM : 8 ≤ M) (h8 : 8 ∣ M) :
    (s.image (threeStep M)).card ≤ M / 4 := by
  obtain ⟨q, hq⟩ := h8
  let R := Finset.range q
  let A := R.image (fun i : ℕ => 8 * i)
  let B := R.image (fun i : ℕ => 8 * i + 2)

  have hsub : s.image (threeStep M) ⊆ A ∪ B := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    have hylt : threeStep M x < M := by
      unfold threeStep
      exact Nat.mod_lt _ (by omega : 0 < M)
    have hmem : threeStep M x / 8 ∈ R := by
      apply Finset.mem_range.mpr
      omega
    have hdecomp := Nat.mod_add_div (threeStep M x) 8
    apply Finset.mem_union.mpr
    rcases threeStep_mod_eight M x hM ⟨q, hq⟩ with hr | hr
    · left
      apply Finset.mem_image.mpr
      exact ⟨threeStep M x / 8, hmem, by omega⟩
    · right
      apply Finset.mem_image.mpr
      exact ⟨threeStep M x / 8, hmem, by omega⟩

  calc
    (s.image (threeStep M)).card ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := by apply Finset.card_union_le
    _ ≤ R.card + R.card := by
      apply Nat.add_le_add <;> apply Finset.card_image_le
    _ = M / 4 := by
      simp only [R, Finset.card_range]
      omega

/-- In particular, take all normalized seeds at level M-3 together. -/
theorem normalized_image_card_le (M : ℕ) (hM : 8 ≤ M) (h8 : 8 ∣ M) :
    ((Finset.range (M - 3)).image (threeStep M)).card ≤ M / 4 :=
  threeStep_image_card_le M (Finset.range (M - 3)) hM h8

end Woomou

#print axioms Woomou.threeStep_image_card_le
