import FiniteQuantizedLogistic

/-!
Woomou: exact rational phase certificates for finite quantized logistic maps.

All certificate checks concern rational inequalities and finite rows.
The soundness theorems connect those checks to the imported `gridStep`.

`Coherent 0 4 cells` expresses:
* the first cell starts at zero;
* each cell has positive width;
* consecutive endpoints agree;
* the final endpoint is four.

`RowsSeparated` additionally certifies that equal rows have equal endpoints.
Consequently, every certified cell is exactly its row's parameter fiber
inside [0,4).
-/

namespace WoomouBifADC

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

/-! ## Coefficients and exact point certificates -/

/-- The subtraction here is rational subtraction. Since `i ≤ N`, this is
also the rational value of `i * (N - i) / N` with natural subtraction. -/
def coeff (N : ℕ) (i : Fin (N + 1)) : ℚ :=
  (i.val : ℚ) * ((N : ℚ) - (i.val : ℚ)) / (N : ℚ)

theorem coeff_nonneg (N : ℕ) (i : Fin (N + 1)) :
    0 ≤ coeff N i := by
  have hi : (i.val : ℚ) ≤ (N : ℚ) := by
    exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  unfold coeff
  exact div_nonneg
    (mul_nonneg (by positivity) (sub_nonneg.mpr hi))
    (by positivity)

theorem rawCode_eq_coeff (N : ℕ) (r : ℚ) (i : Fin (N + 1)) :
    rawCode N r i = coeff N i * r := by
  by_cases hn : N = 0
  · subst N
    simp [rawCode, logistic, level, coeff]
  · have hq : (N : ℚ) ≠ 0 := by
      exact_mod_cast hn
    unfold rawCode logistic level coeff
    field_simp [hq] <;> ring

/-- An exact, decidable half-up rounding certificate at one parameter. -/
def PointCertified
    (N : ℕ) (r : ℚ) (row : Fin (N + 1) → Fin (N + 1)) : Prop :=
  0 ≤ r ∧ r ≤ 4 ∧
    ∀ i : Fin (N + 1),
      ((row i).val : ℚ) - 1 / 2 ≤ coeff N i * r ∧
      coeff N i * r < ((row i).val : ℚ) + 1 / 2

instance (N : ℕ) (r : ℚ) (row : Fin (N + 1) → Fin (N + 1)) :
    Decidable (PointCertified N r row) := by
  unfold PointCertified
  infer_instance

theorem pointCertified_sound
    {N : ℕ} {r : ℚ} {row : Fin (N + 1) → Fin (N + 1)}
    (h : PointCertified N r row) :
    gridStep N r = row := by
  rcases h with ⟨hr0, hr4, hrow⟩
  funext i
  obtain ⟨hl, hu⟩ := hrow i
  have hnonneg :
      (0 : ℚ) ≤ coeff N i * r + (1 / 2 : ℚ) := by
    have hm : (0 : ℚ) ≤ coeff N i * r :=
      mul_nonneg (coeff_nonneg N i) hr0
    linarith
  have hf :
      Nat.floor (coeff N i * r + (1 / 2 : ℚ)) = (row i).val := by
    apply (Nat.floor_eq_iff hnonneg).2
    constructor <;> push_cast <;> linarith
  apply Fin.ext
  rw [gridStep_val N r hr0 hr4 i, rawCode_eq_coeff]
  convert! hf using 1

/-! ## Half-open phase cells -/

structure PhaseCell (N : ℕ) where
  L : ℚ
  U : ℚ
  row : Fin (N + 1) → Fin (N + 1)

namespace PhaseCell

/--
The upper endpoint inequality is non-strict because `U` is excluded.

When the coefficient is positive, `r < U` supplies strictness.
The final implication explicitly handles the zero-coefficient case.
-/
def Certified {N : ℕ} (c : PhaseCell N) : Prop :=
  0 ≤ c.L ∧ c.L < c.U ∧ c.U ≤ 4 ∧
    ∀ i : Fin (N + 1),
      ((c.row i).val : ℚ) - 1 / 2 ≤ coeff N i * c.L ∧
      coeff N i * c.U ≤ ((c.row i).val : ℚ) + 1 / 2 ∧
      (coeff N i = 0 →
        coeff N i * c.U < ((c.row i).val : ℚ) + 1 / 2)

instance {N : ℕ} (c : PhaseCell N) : Decidable c.Certified := by
  unfold Certified
  infer_instance

theorem certified_point
    {N : ℕ} {c : PhaseCell N} (hc : c.Certified)
    {r : ℚ} (hrL : c.L ≤ r) (hrU : r < c.U) :
    PointCertified N r c.row := by
  rcases hc with ⟨hL0, hLU, hU4, hrow⟩
  refine ⟨le_trans hL0 hrL, le_trans hrU.le hU4, ?_⟩
  intro i
  obtain ⟨hl, hu, hzguard⟩ := hrow i
  have ha : (0 : ℚ) ≤ coeff N i := coeff_nonneg N i
  constructor
  · exact le_trans hl (mul_le_mul_of_nonneg_left hrL ha)
  · by_cases hz : coeff N i = 0
    · simpa only [hz, zero_mul] using hzguard hz
    · have hp : (0 : ℚ) < coeff N i := by
        rcases lt_or_eq_of_le ha with hp | he
        · exact hp
        · exact False.elim (hz he.symm)
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hrU hp) hu

theorem certified_sound
    {N : ℕ} {c : PhaseCell N} (hc : c.Certified)
    {r : ℚ} (hrL : c.L ≤ r) (hrU : r < c.U) :
    gridStep N r = c.row :=
  pointCertified_sound (certified_point hc hrL hrU)

end PhaseCell

/-! ## Ordered finite covers -/

/--
For an empty list, the current endpoint must equal the final endpoint.
For a nonempty list, its head starts at the current endpoint and its tail
starts at the head's upper endpoint.
-/
def Coherent {N : ℕ} (a b : ℚ) : List (PhaseCell N) → Prop
  | [] => a = b
  | c :: cs => c.L = a ∧ c.L < c.U ∧ Coherent c.U b cs

instance {N : ℕ} (a b : ℚ) (cs : List (PhaseCell N)) :
    Decidable (Coherent a b cs) := by
  induction cs generalizing a with
  | nil =>
      change Decidable (a = b)
      infer_instance
  | cons c cs ih =>
      letI : Decidable (Coherent c.U b cs) := ih c.U
      change Decidable
        (c.L = a ∧ c.L < c.U ∧ Coherent c.U b cs)
      infer_instance

def AllCertified {N : ℕ} : List (PhaseCell N) → Prop
  | [] => True
  | c :: cs => c.Certified ∧ AllCertified cs

instance {N : ℕ} (cs : List (PhaseCell N)) :
    Decidable (AllCertified cs) := by
  induction cs with
  | nil =>
      change Decidable True
      infer_instance
  | cons c cs ih =>
      letI : Decidable (AllCertified cs) := ih
      change Decidable (c.Certified ∧ AllCertified cs)
      infer_instance

theorem allCertified_mem {N : ℕ} (cs : List (PhaseCell N)) :
    AllCertified cs → ∀ c ∈ cs, c.Certified := by
  induction cs with
  | nil =>
      intro h c hc
      simp at hc
  | cons d ds ih =>
      intro h c hc
      rcases List.mem_cons.mp hc with he | hc
      · subst c
        exact h.1
      · exact ih h.2 c hc

def DiagramCertified {N : ℕ} (cs : List (PhaseCell N)) : Prop :=
  Coherent 0 4 cs ∧ AllCertified cs

instance {N : ℕ} (cs : List (PhaseCell N)) :
    Decidable (DiagramCertified cs) := by
  unfold DiagramCertified
  infer_instance

theorem coherent_cover {N : ℕ} (cs : List (PhaseCell N)) :
    ∀ {a b r : ℚ},
      Coherent a b cs → a ≤ r → r < b →
      ∃ c ∈ cs, c.L ≤ r ∧ r < c.U := by
  induction cs with
  | nil =>
      intro a b r h hr hrb
      change a = b at h
      exfalso
      linarith
  | cons c cs ih =>
      intro a b r h hr hrb
      rcases h with ⟨hcL, hcLU, htail⟩
      by_cases hru : r < c.U
      · refine ⟨c, by simp, ?_, hru⟩
        simpa only [hcL] using hr
      · obtain ⟨d, hd, hdL, hdU⟩ :=
          ih htail (le_of_not_gt hru) hrb
        exact ⟨d, List.mem_cons_of_mem c hd, hdL, hdU⟩

theorem coherent_lower {N : ℕ} (cs : List (PhaseCell N)) :
    ∀ {a b : ℚ},
      Coherent a b cs → ∀ c ∈ cs, a ≤ c.L := by
  induction cs with
  | nil =>
      intro a b h c hc
      simp at hc
  | cons d ds ih =>
      intro a b h c hc
      rcases h with ⟨hdL, hdLU, htail⟩
      rcases List.mem_cons.mp hc with he | hc
      · subst c
        exact le_of_eq hdL.symm
      · calc
          a = d.L := hdL.symm
          _ ≤ d.U := hdLU.le
          _ ≤ c.L := ih htail c hc

theorem coherent_unique {N : ℕ} (cs : List (PhaseCell N)) :
    ∀ {a b r : ℚ},
      Coherent a b cs →
      ∀ c ∈ cs, ∀ d ∈ cs,
        c.L ≤ r → r < c.U →
        d.L ≤ r → r < d.U →
        c = d := by
  induction cs with
  | nil =>
      intro a b r h c hc
      simp at hc
  | cons e es ih =>
      intro a b r h c hc d hd hcL hcU hdL hdU
      rcases h with ⟨heL, heLU, htail⟩
      rcases List.mem_cons.mp hc with hce | hc
      · subst c
        rcases List.mem_cons.mp hd with hde | hd
        · exact hde.symm
        · have hlow : e.U ≤ d.L :=
            coherent_lower es htail d hd
          exfalso
          linarith
      · rcases List.mem_cons.mp hd with hde | hd
        · subst d
          have hlow : e.U ≤ c.L :=
            coherent_lower es htail c hc
          exfalso
          linarith
        · exact ih htail c hc d hd hcL hcU hdL hdU

/-! ## Complete classification -/

theorem phase_partition
    {N : ℕ} {cs : List (PhaseCell N)}
    (h : DiagramCertified cs)
    {r : ℚ} (hr0 : 0 ≤ r) (hr4 : r < 4) :
    ∃! c : PhaseCell N, c ∈ cs ∧ c.L ≤ r ∧ r < c.U := by
  obtain ⟨c, hc, hcL, hcU⟩ :=
    coherent_cover cs h.1 hr0 hr4
  refine ⟨c, ⟨hc, hcL, hcU⟩, ?_⟩
  intro d hd
  exact coherent_unique cs h.1
    d hd.1 c hc hd.2.1 hd.2.2 hcL hcU

theorem phase_classification
    {N : ℕ} {cs : List (PhaseCell N)}
    (h : DiagramCertified cs)
    {r : ℚ} (hr0 : 0 ≤ r) (hr4 : r < 4) :
    ∃ c ∈ cs,
      c.L ≤ r ∧ r < c.U ∧ gridStep N r = c.row := by
  obtain ⟨c, hc, hcL, hcU⟩ :=
    coherent_cover cs h.1 hr0 hr4
  exact ⟨c, hc, hcL, hcU,
    PhaseCell.certified_sound
      (allCertified_mem cs h.2 c hc) hcL hcU⟩

theorem phase_classification_iff
    {N : ℕ} {cs : List (PhaseCell N)}
    (h : DiagramCertified cs)
    {r : ℚ} (hr0 : 0 ≤ r) (hr4 : r < 4)
    (row : Fin (N + 1) → Fin (N + 1)) :
    gridStep N r = row ↔
      ∃ c ∈ cs, c.L ≤ r ∧ r < c.U ∧ c.row = row := by
  constructor
  · intro he
    obtain ⟨c, hc, hcL, hcU⟩ :=
      coherent_cover cs h.1 hr0 hr4
    refine ⟨c, hc, hcL, hcU, ?_⟩
    exact
      (PhaseCell.certified_sound
        (allCertified_mem cs h.2 c hc) hcL hcU).symm.trans he
  · rintro ⟨c, hc, hcL, hcU, hrow⟩
    exact
      (PhaseCell.certified_sound
        (allCertified_mem cs h.2 c hc) hcL hcU).trans hrow

/-! ## Exact row fibers / maximal constant-row cells -/

/--
A decidable finite comparison certificate.

Pointwise row equality is used explicitly, so checking this predicate
requires only equality of finite codes, not equality of arbitrary functions.
-/
def RowsSeparated {N : ℕ} (cs : List (PhaseCell N)) : Prop :=
  ∀ c ∈ cs, ∀ d ∈ cs,
    (∀ i : Fin (N + 1), c.row i = d.row i) →
      c.L = d.L ∧ c.U = d.U

instance {N : ℕ} (cs : List (PhaseCell N)) :
    Decidable (RowsSeparated cs) := by
  unfold RowsSeparated
  infer_instance

/--
Within the admissible half-open parameter domain, the entire fiber of
`c.row` is exactly `c`'s half-open interval. In particular it cannot be
extended within that domain while retaining the same transition map.
-/
theorem phase_cell_fiber
    {N : ℕ} {cs : List (PhaseCell N)}
    (h : DiagramCertified cs) (hsep : RowsSeparated cs)
    {c : PhaseCell N} (hc : c ∈ cs)
    {r : ℚ} (hr0 : 0 ≤ r) (hr4 : r < 4) :
    gridStep N r = c.row ↔ c.L ≤ r ∧ r < c.U := by
  constructor
  · intro he
    obtain ⟨d, hd, hdL, hdU, hs⟩ :=
      phase_classification h hr0 hr4
    have hrows : ∀ i : Fin (N + 1), d.row i = c.row i := by
      intro i
      exact congrFun (hs.symm.trans he) i
    obtain ⟨hL, hU⟩ := hsep d hd c hc hrows
    simpa only [hL, hU] using (And.intro hdL hdU)
  · rintro ⟨hcL, hcU⟩
    exact PhaseCell.certified_sound
      (allCertified_mem cs h.2 c hc) hcL hcU

end WoomouBifADC

#print axioms WoomouBifADC.rawCode_eq_coeff
#print axioms WoomouBifADC.pointCertified_sound
#print axioms WoomouBifADC.PhaseCell.certified_sound
#print axioms WoomouBifADC.coherent_cover
#print axioms WoomouBifADC.phase_partition
#print axioms WoomouBifADC.phase_classification
#print axioms WoomouBifADC.phase_classification_iff
#print axioms WoomouBifADC.phase_cell_fiber
