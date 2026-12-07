import Mathlib.Tactic

/-!
# Residue covers and block coefficients for A177356

Credit: Woomou.

`states M Q R` is the full inverse image of `R` under reduction modulo `Q`,
restricted to the half-open interval `[0, M)`.
-/

namespace Woomou

open scoped BigOperators

def states (M Q : ℕ) (R : Finset ℕ) : Finset ℕ :=
  (Finset.range M).filter (fun y => y % Q ∈ R)

@[simp] theorem mem_states {M Q y : ℕ} {R : Finset ℕ} :
    y ∈ states M Q R ↔ y < M ∧ y % Q ∈ R := by
  simp only [states, Finset.mem_filter, Finset.mem_range]

/-- In a whole number of rows of width `Q`, every canonical residue
occurs once per row. -/
theorem card_states_mul {Q rows : ℕ} {R : Finset ℕ}
    (hQ : 0 < Q) (hR : R ⊆ Finset.range Q) :
    (states (rows * Q) Q R).card = R.card * rows := by
  calc
    (states (rows * Q) Q R).card = (R.product (Finset.range rows)).card := by
      apply Finset.card_bij (fun y _ => (y % Q, y / Q))
      · intro y hy
        obtain ⟨hylt, hyr⟩ := mem_states.mp hy
        apply Finset.mem_product.mpr
        refine ⟨hyr, Finset.mem_range.mpr ?_⟩
        apply (Nat.div_lt_iff_lt_mul hQ).2
        simpa [Nat.mul_comm] using hylt
      · intro a ha b hb hab
        have hm : a % Q = b % Q := congrArg Prod.fst hab
        have hd : a / Q = b / Q := congrArg Prod.snd hab
        calc
          a = a % Q + Q * (a / Q) := (Nat.mod_add_div a Q).symm
          _ = b % Q + Q * (b / Q) := by rw [hm, hd]
          _ = b := Nat.mod_add_div b Q
      · rintro ⟨r, j⟩ hp
        obtain ⟨hr, hj⟩ := Finset.mem_product.mp hp
        have hrlt : r < Q := Finset.mem_range.mp (hR hr)
        have hjlt : j < rows := Finset.mem_range.mp hj
        have hm : (r + Q * j) % Q = r := by
          rw [Nat.add_mod]
          simp [Nat.mod_eq_of_lt hrlt]
        have hd : (r + Q * j) / Q = j := by
          have he := Nat.mod_add_div (r + Q * j) Q
          rw [hm] at he
          have he' : Q * ((r + Q * j) / Q) = Q * j :=
            Nat.add_left_cancel he
          exact mul_left_cancel₀ (ne_of_gt hQ) he'
        have hlt : r + Q * j < rows * Q := calc
          r + Q * j < Q + Q * j := Nat.add_lt_add_right hrlt _
          _ = (j + 1) * Q := by ring
          _ ≤ rows * Q := Nat.mul_le_mul_right Q hjlt
        refine ⟨r + Q * j, mem_states.mpr ⟨hlt, ?_⟩, ?_⟩
        · simpa only [hm] using hr
        · exact Prod.ext hm hd
    _ = R.card * rows := by simp

/-- Exact count when `Q ∣ M`. The hypothesis on `R` says its elements
are canonical representatives, so `R.card` really counts classes. -/
theorem card_states_of_dvd {M Q : ℕ} {R : Finset ℕ}
    (hQ : 0 < Q) (hR : R ⊆ Finset.range Q) (hdiv : Q ∣ M) :
    (states M Q R).card = R.card * (M / Q) := by
  calc
    (states M Q R).card = (states ((M / Q) * Q) Q R).card :=
      congrArg (fun m : ℕ => (states m Q R).card)
        (Nat.div_mul_cancel hdiv).symm
    _ = R.card * (M / Q) := card_states_mul hQ hR

/-- For positive `Q`, the ceiling of `M / Q`, using only naturals. -/
def ceilQuot (M Q : ℕ) : ℕ := (M + Q - 1) / Q

theorem le_ceilQuot_mul {M Q : ℕ} (hQ : 0 < Q) :
    M ≤ ceilQuot M Q * Q := by
  unfold ceilQuot
  rw [Nat.mul_comm ((M + Q - 1) / Q) Q]
  have he := Nat.mod_add_div (M + Q - 1) Q
  have hr := Nat.mod_lt (M + Q - 1) hQ
  omega

/-- A set `Y` below `M` covered by the residues in `R` has at most
`R.card * ceilQuot M Q` elements. No canonicality assumption on `R`
is needed for the inequality. -/
theorem card_le_residue_cover {M Q : ℕ} {Y R : Finset ℕ}
    (hQ : 0 < Q) (hlt : ∀ y ∈ Y, y < M)
    (hres : ∀ y ∈ Y, y % Q ∈ R) :
    Y.card ≤ R.card * ceilQuot M Q := by
  let C := R.filter (fun r => r < Q)
  have hC : C ⊆ Finset.range Q := by
    intro r hr
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
  have hCR : C ⊆ R := by
    intro r hr
    exact (Finset.mem_filter.mp hr).1
  have hin : Y ⊆ states (ceilQuot M Q * Q) Q C := by
    intro y hy
    apply mem_states.mpr
    exact ⟨lt_of_lt_of_le (hlt y hy) (le_ceilQuot_mul hQ),
      Finset.mem_filter.mpr ⟨hres y hy, Nat.mod_lt y hQ⟩⟩
  calc
    Y.card ≤ (states (ceilQuot M Q * Q) Q C).card := Finset.card_le_card hin
    _ = C.card * ceilQuot M Q := card_states_mul hQ hC
    _ ≤ R.card * ceilQuot M Q :=
      Nat.mul_le_mul_right _ (Finset.card_le_card hCR)

theorem card_states_le {M Q : ℕ} (R : Finset ℕ) (hQ : 0 < Q) :
    (states M Q R).card ≤ R.card * ceilQuot M Q :=
  card_le_residue_cover hQ
    (fun _ hy => (mem_states.mp hy).1)
    (fun _ hy => (mem_states.mp hy).2)

/-! ## Counting block coefficients -/

/-- An annihilator is sufficient: one need not prove that `p` is the
*least* positive period of the coefficient. -/
private theorem reduced_smul {A : Type*} [AddCommMonoid A]
    (a : A) (d p : ℕ) (hp : p • a = 0) :
    (d % p) • a = d • a := by
  calc
    (d % p) • a = (d % p) • a + (d / p) • (p • a) := by simp [hp]
    _ = (d % p + (d / p) * p) • a := by rw [add_smul, mul_smul]
    _ = d • a := by rw [Nat.mul_comm (d / p) p, Nat.mod_add_div]

/-- Suppose each endpoint residue is read from a sum of digit
contributions. If `p i` annihilates coefficient `c i`, the digit at `i`
can be encoded in `Fin (min b (p i))`. No injectivity of the readout
and no independence of the actual trajectory digits are required. -/
theorem card_le_coeff_cover {ι A : Type*} [Fintype ι] [AddCommMonoid A]
    {M Q b : ℕ} {Y : Finset ℕ}
    (hQ : 0 < Q) (hlt : ∀ y ∈ Y, y < M)
    (c : ι → A) (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (hkill : ∀ i, p i • c i = 0)
    (out : A → ℕ)
    (hword : ∀ y ∈ Y, ∃ d : ι → Fin b,
      y % Q = out (∑ i, (d i).val • c i)) :
    Y.card ≤ (∏ i, min b (p i)) * ceilQuot M Q := by
  classical
  let enc : ((i : ι) → Fin (min b (p i))) → ℕ :=
    fun w => out (∑ i, (w i).val • c i)
  let R : Finset ℕ := Finset.univ.image enc
  have hres : ∀ y ∈ Y, y % Q ∈ R := by
    intro y hy
    obtain ⟨d, hd⟩ := hword y hy
    let w : (i : ι) → Fin (min b (p i)) := fun i =>
      ⟨(d i).val % p i, by
        have h₁ := Nat.mod_le (d i).val (p i)
        have h₂ := (d i).isLt
        have h₃ := Nat.mod_lt (d i).val (hp i)
        omega⟩
    refine Finset.mem_image.mpr ⟨w, Finset.mem_univ _, ?_⟩
    rw [hd]
    change out (∑ i, ((d i).val % p i) • c i) =
      out (∑ i, (d i).val • c i)
    apply congrArg out
    apply Finset.sum_congr rfl
    intro i _
    exact reduced_smul (c i) (d i).val (p i) (hkill i)
  have hc : R.card ≤ ∏ i, min b (p i) := by
    calc
      R.card ≤ (Finset.univ : Finset ((i : ι) → Fin (min b (p i)))).card :=
        Finset.card_image_le
      _ = _ := by simp [Fintype.card_pi]
  exact (card_le_residue_cover hQ hlt hres).trans (Nat.mul_le_mul_right _ hc)

/-! ## The concrete A177356 block

Lean index `i : Fin t` represents paper index `i.val + 1`.
We put the minus sign in the readout, not in the natural coefficient.
-/

def blockCoeff (b m t : ℕ) (i : Fin t) : ℕ :=
  (m + (i.val + 1)) * b ^ (t - (i.val + 1))

def blockPeriod (b m t : ℕ) (i : Fin t) : ℕ :=
  b ^ (i.val + 1) / Nat.gcd (b ^ (i.val + 1)) (m + (i.val + 1))

private theorem gcd_period_spec (u v w : ℕ) (hu : 0 < u) :
    0 < u / Nat.gcd u v ∧
    u * w ∣ (u / Nat.gcd u v) * (v * w) := by
  let g := Nat.gcd u v
  have he : (u / g) * g = u := Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
  constructor
  · change 0 < u / g
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul] at he
    exact (Nat.ne_of_gt hu) he.symm
  · obtain ⟨k, hk⟩ : g ∣ v := Nat.gcd_dvd_right u v
    refine ⟨k, ?_⟩
    change (u / g) * (v * w) = (u * w) * k
    calc
      (u / g) * (v * w) = (u / g) * ((g * k) * w) :=
        congrArg (fun x : ℕ => (u / g) * (x * w)) hk
      _ = ((u / g) * g) * w * k := by ring
      _ = (u * w) * k := by rw [he]

private theorem smul_cast_eq_zero {Q p v : ℕ} (h : Q ∣ p * v) :
    p • (v : ZMod Q) = 0 := by
  obtain ⟨k, hk⟩ := h
  calc
    p • (v : ZMod Q) = ((p * v : ℕ) : ZMod Q) := by
      simp only [nsmul_eq_mul, Nat.cast_mul]
    _ = 0 := by rw [hk]; simp

/-- The block set bound from the endpoint word representation.
`hword` is exactly the residue information needed from the dynamics. -/
theorem card_block_of_words {b m t : ℕ} {Y : Finset ℕ}
    (hb : 0 < b) (hlt : ∀ y ∈ Y, y < m + t)
    (hword : ∀ y ∈ Y, ∃ d : Fin t → Fin b,
      y % (b ^ t) =
        (-(∑ i : Fin t, (d i).val •
          (blockCoeff b m t i : ZMod (b ^ t)))).val) :
    Y.card ≤ (∏ i : Fin t, min b (blockPeriod b m t i)) *
      ceilQuot (m + t) (b ^ t) := by
  have hs (i : Fin t) :
      0 < blockPeriod b m t i ∧
      b ^ t ∣ blockPeriod b m t i * blockCoeff b m t i := by
    let j := i.val + 1
    have hj : j ≤ t := i.isLt
    have hx := gcd_period_spec (b ^ j) (m + j) (b ^ (t - j)) (pow_pos hb j)
    have he : b ^ j * b ^ (t - j) = b ^ t := by
      rw [← pow_add, show j + (t - j) = t by omega]
    rw [he] at hx
    exact hx
  exact card_le_coeff_cover (pow_pos hb t) hlt
    (fun i : Fin t => (blockCoeff b m t i : ZMod (b ^ t)))
    (blockPeriod b m t) (fun i => (hs i).1)
    (fun i => smul_cast_eq_zero (hs i).2)
    (fun s : ZMod (b ^ t) => (-s).val) hword

end Woomou

#print axioms Woomou.card_block_of_words
