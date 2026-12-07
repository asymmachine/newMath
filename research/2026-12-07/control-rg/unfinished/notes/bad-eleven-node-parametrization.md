The equivalence is `Option (Slope K) ≃ Point K`: `none` represents the node, and `some t` represents the point with slope `t`. It works over **every field**. The assumption `(2 : K) ≠ 0` enters only in the count, where it ensures the two excluded slopes are distinct.

I don’t have a Lean runner or external API access in this session, so I can’t report a compiler run. The following is a standalone Mathlib file with no `sorry`.

```lean
import Mathlib

namespace LeanMathContribution.NodalCubic

abbrev Point (K : Type*) [Field K] :=
  {p : K × K // p.2 ^ 2 = p.1 ^ 2 * (p.1 + 1)}

abbrev Slope (K : Type*) [Field K] :=
  {t : K // t ≠ 1 ∧ t ≠ -1}

variable {K : Type*} [Field K]

def origin : Point K :=
  ⟨(0, 0), by simp⟩

def onSlope (t : Slope K) : Point K :=
  ⟨(t.1 ^ 2 - 1, t.1 * (t.1 ^ 2 - 1)), by
    change (t.1 * (t.1 ^ 2 - 1)) ^ 2 =
      (t.1 ^ 2 - 1) ^ 2 * ((t.1 ^ 2 - 1) + 1)
    ring⟩

theorem slope_u_ne_zero (t : Slope K) : t.1 ^ 2 - 1 ≠ 0 := by
  intro h
  have hf : (t.1 - 1) * (t.1 + 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hf with hpos | hneg
  · exact t.2.1 (sub_eq_zero.mp hpos)
  · apply t.2.2
    linear_combination hneg

/-- The curve equation after dividing by `u²` on the open set `u ≠ 0`. -/
theorem slope_sq (p : Point K) (hu : p.1.1 ≠ 0) :
    (p.1.2 / p.1.1) ^ 2 = p.1.1 + 1 := by
  rw [div_pow, p.property]
  field_simp [hu] <;> ring

def recoverSlope (p : Point K) (hu : p.1.1 ≠ 0) : Slope K :=
  ⟨p.1.2 / p.1.1, by
    have hs := slope_sq p hu
    constructor
    · intro he
      rw [he] at hs
      apply hu
      linear_combination -hs
    · intro he
      rw [he] at hs
      apply hu
      linear_combination -hs⟩

def evaluate : Option (Slope K) → Point K
  | none => origin
  | some t => onSlope t

noncomputable def classify (p : Point K) : Option (Slope K) := by
  classical
  exact if hu : p.1.1 = 0 then none else some (recoverSlope p hu)

/-- One point for the origin, and one point for each slope other than `±1`. -/
noncomputable def paramEquiv : Option (Slope K) ≃ Point K where
  toFun := evaluate
  invFun := classify
  left_inv := by
    intro a
    cases a with
    | none =>
        change classify (origin (K := K)) = none
        simp [classify, origin]
    | some t =>
        change classify (onSlope t) = some t
        have hu : (onSlope t).1.1 ≠ 0 := slope_u_ne_zero t
        rw [classify, dif_neg hu]
        apply congrArg some
        apply Subtype.ext
        change (t.1 * (t.1 ^ 2 - 1)) / (t.1 ^ 2 - 1) = t.1
        field_simp [slope_u_ne_zero t] <;> ring
  right_inv := by
    intro p
    change evaluate (classify p) = p
    by_cases hu : p.1.1 = 0
    · rw [classify, dif_pos hu]
      have hvv : p.1.2 * p.1.2 = 0 := by
        simpa [hu, pow_two] using p.property
      have hv : p.1.2 = 0 := (mul_eq_zero.mp hvv).elim id id
      apply Subtype.ext
      exact Prod.ext hu.symm hv.symm
    · rw [classify, dif_neg hu]
      have hx : (p.1.2 / p.1.1) ^ 2 - 1 = p.1.1 := by
        linear_combination slope_sq p hu
      apply Subtype.ext
      apply Prod.ext
      · exact hx
      · change (p.1.2 / p.1.1) * ((p.1.2 / p.1.1) ^ 2 - 1) = p.1.2
        rw [hx]
        field_simp [hu] <;> ring

/-- Affine count; there is no point at infinity in `Point K`. -/
theorem card_point [Fintype K] [DecidableEq K] (h₂ : (2 : K) ≠ 0) :
    Fintype.card (Point K) = Fintype.card K - 1 := by
  have hne : (1 : K) ≠ -1 := by
    intro h
    apply h₂
    linear_combination h
  let s : Finset K := {1, -1}
  have hs : s.card = 2 := Finset.card_pair hne
  have ht : Fintype.card (Slope K) = (sᶜ).card := by
    apply Fintype.card_of_subtype
    intro t
    simp [s, not_or]
  have he := Fintype.card_congr (paramEquiv (K := K))
  rw [Fintype.card_option, ht] at he
  have hsum := Finset.card_add_card_compl s
  omega

/-! Translation to `y² + y = x³ - x²` in characteristic 11. -/

abbrev Original (K : Type*) [Field K] :=
  {p : K × K // p.2 ^ 2 + p.2 = p.1 ^ 3 - p.1 ^ 2}

theorem translate_iff [CharP K 11] (u v : K) :
    (v + 5) ^ 2 + (v + 5) = (u + 8) ^ 3 - (u + 8) ^ 2 ↔
      v ^ 2 = u ^ 2 * (u + 1) := by
  have h11 : (11 : K) = 0 := by
    simpa using (CharP.cast_eq_zero K 11)
  constructor
  · intro h
    linear_combination h - (v - 2 * u ^ 2 - 16 * u - 38) * h11
  · intro h
    linear_combination h + (v - 2 * u ^ 2 - 16 * u - 38) * h11

def translateEquiv [CharP K 11] : Point K ≃ Original K where
  toFun p :=
    ⟨(p.1.1 + 8, p.1.2 + 5), (translate_iff p.1.1 p.1.2).2 p.property⟩
  invFun p :=
    ⟨(p.1.1 - 8, p.1.2 - 5),
      (translate_iff (p.1.1 - 8) (p.1.2 - 5)).1 (by
        simpa only [sub_add_cancel] using p.property)⟩
  left_inv p := by
    apply Subtype.ext
    change (p.1.1 + 8 - 8, p.1.2 + 5 - 5) = p.1
    simp
  right_inv p := by
    apply Subtype.ext
    change (p.1.1 - 8 + 8, p.1.2 - 5 + 5) = p.1
    simp

theorem card_original [CharP K 11] [Fintype K] [DecidableEq K] :
    Fintype.card (Original K) = Fintype.card K - 1 := by
  have h11 : (11 : K) = 0 := by
    simpa using (CharP.cast_eq_zero K 11)
  have h₂ : (2 : K) ≠ 0 := by
    intro h
    apply (one_ne_zero : (1 : K) ≠ 0)
    linear_combination h11 - 5 * h
  exact (Fintype.card_congr (translateEquiv (K := K))).symm.trans
    (card_point h₂)

end LeanMathContribution.NodalCubic
```

The translation certificate is the integer polynomial identity
\[
\begin{aligned}
&(v+5)^2+(v+5)-\big((u+8)^3-(u+8)^2\big)\\
&\qquad = v^2-u^2(u+1)+11\big(v-2u^2-16u-38\big).
\end{aligned}
\]
Thus in characteristic \(11\) the two residuals agree, and subtracting \((8,5)\) gives the inverse translation on **all** affine points. In particular, \((8,5)\) is the node. At every other point of the original equation the unique parameter is \(t=(y-5)/(x-8)\).