import Mathlib.Tactic

namespace TauCetiFinitePacking

noncomputable section

-- A Row is the value at one spatial point or one frequency.
-- A Packet consists of two such values.
abbrev Row := ℝ × ℝ
abbrev Packet := Row × Row

def kernel (a c : ℝ) : ℝ × ℝ := (a + c, a - c)

-- Scalar Parseval, with output weights (1/2, 1/2).
theorem scalar_energy (a c : ℝ) :
    ((kernel a c).1 ^ 2 + (kernel a c).2 ^ 2) / 2 =
      a ^ 2 + c ^ 2 := by
  change ((a + c) ^ 2 + (a - c) ^ 2) / 2 = a ^ 2 + c ^ 2
  ring

theorem scalar_L2 (a c : ℝ) :
    Real.sqrt (((kernel a c).1 ^ 2 + (kernel a c).2 ^ 2) / 2) =
      Real.sqrt (a ^ 2 + c ^ 2) :=
  congrArg Real.sqrt (scalar_energy a c)

-- In particular the scalar isometry is onto.
theorem scalar_inverse (s t : ℝ) :
    kernel ((s + t) / 2) ((s - t) / 2) = (s, t) := by
  apply Prod.ext <;> dsimp [kernel] <;> ring

-- Apply exactly the scalar kernel to each column, not to each row.
def had (x : Packet) : Packet :=
  let u := kernel x.1.1 x.2.1
  let v := kernel x.1.2 x.2.2
  ((u.1, v.1), (u.2, v.2))

def hadLinear : Packet →ₗ[ℝ] Packet where
  toFun := had
  map_add' x y := by
    apply Prod.ext <;> apply Prod.ext <;> simp [had, kernel] <;> ring
  map_smul' r x := by
    apply Prod.ext <;> apply Prod.ext <;>
      simp [had, kernel, smul_eq_mul] <;> ring

def mass (u : Row) : ℝ := |u.1| + |u.2|

def energy (x : Packet) : ℝ := mass x.1 ^ 2 + mass x.2 ^ 2

def inNorm (x : Packet) : ℝ := Real.sqrt (energy x)

def outNorm (y : Packet) : ℝ := Real.sqrt (energy y / 2)

-- Lower comparison: equality is possible for one occupied coordinate.
private theorem row_lower (a b : ℝ) :
    a ^ 2 + b ^ 2 ≤ (|a| + |b|) ^ 2 := by
  nlinarith only [sq_abs a, sq_abs b,
    mul_nonneg (abs_nonneg a) (abs_nonneg b)]

-- Upper comparison: equality is possible for equal coordinate moduli.
private theorem row_upper (a b : ℝ) :
    (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith only [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]

theorem energy_upper (x : Packet) :
    energy (had x) / 2 ≤ 2 * energy x := by
  rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  change ((|a + c| + |b + d|) ^ 2 + (|a - c| + |b - d|) ^ 2) / 2 ≤
    2 * ((|a| + |b|) ^ 2 + (|c| + |d|) ^ 2)
  calc
    _ ≤ (2 * ((a + c) ^ 2 + (b + d) ^ 2) +
         2 * ((a - c) ^ 2 + (b - d) ^ 2)) / 2 := by
      exact div_le_div_of_nonneg_right
        (add_le_add (row_upper (a + c) (b + d))
          (row_upper (a - c) (b - d))) (by norm_num)
    -- Scalar Parseval in each of the two columns.
    _ = 2 * ((a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (row_lower a b) (row_lower c d)) (by norm_num)

theorem norm_upper (x : Packet) :
    outNorm (had x) ≤ Real.sqrt 2 * inNorm x := by
  calc
    outNorm (had x) ≤ Real.sqrt (2 * energy x) :=
      Real.sqrt_le_sqrt (energy_upper x)
    _ = Real.sqrt 2 * inNorm x := by
      rw [inNorm, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

def witness : Packet := ((1, 0), (0, 1))

theorem had_witness : had witness = ((1, 1), (1, -1)) := by
  norm_num [had, kernel, witness]

theorem in_witness : inNorm witness = Real.sqrt 2 := by
  norm_num [inNorm, energy, mass, witness]

theorem out_witness : outNorm (had witness) = 2 := by
  rw [had_witness]
  norm_num [outNorm, energy, mass]

theorem witness_attains :
    outNorm (had witness) = Real.sqrt 2 * inNorm witness := by
  rw [out_witness, in_witness]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

def Bound (C : ℝ) : Prop :=
  ∀ x : Packet, outNorm (had x) ≤ C * inNorm x

theorem bound_iff (C : ℝ) : Bound C ↔ Real.sqrt 2 ≤ C := by
  constructor
  · intro h
    have ht := h witness
    rw [witness_attains] at ht
    have hp : 0 < inNorm witness := by
      rw [in_witness]
      positivity
    by_contra! hlt
    exact (not_lt_of_ge ht) (mul_lt_mul_of_pos_right hlt hp)
  · intro h x
    have hx : 0 ≤ inNorm x := Real.sqrt_nonneg _
    exact (norm_upper x).trans (mul_le_mul_of_nonneg_right h hx)

theorem least_bound : IsLeast {C : ℝ | Bound C} (Real.sqrt 2) := by
  refine ⟨norm_upper, ?_⟩
  intro C hC
  exact (bound_iff C).1 hC

end

end TauCetiFinitePacking

#print axioms TauCetiFinitePacking.least_bound

#print axioms TauCetiFinitePacking.least_bound
