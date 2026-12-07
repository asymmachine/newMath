import Mathlib.Tactic
import Mathlib.Analysis.Complex.AbsMax

noncomputable section
open Set Metric

namespace PolydiscBoundary

variable {ι : Type*}

def disc (a : ι → ℂ) (r : ι → ℝ) : Set (ι → ℂ) :=
  {x | ∀ i, ‖x i - a i‖ ≤ r i}

def torus (a : ι → ℂ) (r : ι → ℝ) : Set (ι → ℂ) :=
  {x | ∀ i, ‖x i - a i‖ = r i}

def phases (ι : Type*) : Set (ι → ℂ) :=
  {u | ∀ i, ‖u i‖ = 1}

def aff (a : ι → ℂ) (r : ι → ℝ) (u : ι → ℂ) : ι → ℂ :=
  fun i => a i + (r i : ℂ) * u i

variable {r : ι → ℝ} {u : ι → ℂ}

theorem coord (a : ι → ℂ) (hr : ∀ i, 0 ≤ r i) (hu : u ∈ phases ι) (i : ι) :
    ‖aff a r u i - a i‖ = r i := by
  have e : aff a r u i - a i = (r i : ℂ) * u i := by
    unfold aff
    abel
  simp [e, norm_mul, hu i, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr i)]

theorem image_aff (a : ι → ℂ) (hr : ∀ i, 0 ≤ r i) :
    aff a r '' phases ι = torus a r := by
  classical
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩ i
    exact coord a hr hv i
  · intro hx
    change ∀ i, ‖x i - a i‖ = r i at hx
    let v : ι → ℂ := fun i =>
      if r i = 0 then 1 else (x i - a i) / (r i : ℂ)
    refine ⟨v, ?_, ?_⟩
    · intro i
      by_cases hi : r i = 0
      · simp [v, hi]
      · simp [v, hi, norm_div, hx i, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hr i)]
    · funext i
      by_cases hi : r i = 0
      · have hxi : x i = a i :=
          sub_eq_zero.mp (norm_eq_zero.mp ((hx i).trans hi))
        simp [aff, hi, hxi]
      · have hc : (r i : ℂ) ≠ 0 := by exact_mod_cast hi
        simp only [aff, v, if_neg hi]
        field_simp [hc] <;> ring

theorem aff_le_iff [Fintype ι] (a : ι → ℂ) (hr : ∀ i, 0 ≤ r i)
    (hu : u ∈ phases ι) (B : ℝ) :
    ‖aff a r u - a‖ ≤ B ↔ 0 ≤ B ∧ ∀ i, r i ≤ B := by
  constructor
  · intro h
    have h0 : 0 ≤ B := (norm_nonneg _).trans h
    refine ⟨h0, fun i => ?_⟩
    have hi := (pi_norm_le_iff_of_nonneg h0).1 h i
    change ‖aff a r u i - a i‖ ≤ B at hi
    simpa only [coord a hr hu i] using hi
  · rintro ⟨h0, hb⟩
    apply (pi_norm_le_iff_of_nonneg h0).2
    intro i
    change ‖aff a r u i - a i‖ ≤ B
    simpa only [coord a hr hu i] using hb i

theorem aff_norm [Fintype ι] (a : ι → ℂ) (hr : ∀ i, 0 ≤ r i)
    (hu : u ∈ phases ι) : ‖aff a r u - a‖ = ‖r‖ := by
  have hri (i : ι) : ‖r i‖ = r i := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hr i)]
  apply le_antisymm
  · apply (aff_le_iff a hr hu _).2
    have h : ∀ i, ‖r i‖ ≤ ‖r‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg r)).1 (le_refl ‖r‖)
    exact ⟨norm_nonneg _, fun i => by simpa only [hri i] using h i⟩
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    have h := ((aff_le_iff a hr hu _).1 (le_refl ‖aff a r u - a‖)).2 i
    simpa only [hri i] using h

private theorem diskStep {g : ℂ → ℂ} {c z : ℂ} {s B : ℝ}
    (hg : Differentiable ℂ g) (hz : ‖z - c‖ ≤ s)
    (h : ∀ w, ‖w - c‖ = s → ‖g w‖ ≤ B) : ‖g z‖ ≤ B := by
  by_cases hs : s = 0
  · subst s
    exact h z (le_antisymm hz (norm_nonneg _))
  · have hz' : z ∈ closedBall c s := by
      simpa [mem_closedBall, dist_eq_norm] using hz
    have hb : ∀ w ∈ sphere c s, ‖g w‖ ≤ B := by
      intro w hw
      exact h w (by simpa [mem_sphere, dist_eq_norm] using hw)
    exact Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball c s)
      isBounded_ball hg.diffContOnCl (by rwa [frontier_ball c hs])
      ((closure_ball c hs).symm ▸ hz')

theorem bound_iff [Fintype ι] [DecidableEq ι] {a : ι → ℂ}
    {p : (ι → ℂ) → ℂ}
    (hf : ∀ (x : ι → ℂ) (j : ι),
      Differentiable ℂ (fun w : ℂ => p (Function.update x j w))) (B : ℝ) :
    (∀ x ∈ disc a r, ‖p x‖ ≤ B) ↔ (∀ x ∈ torus a r, ‖p x‖ ≤ B) := by
  constructor
  · intro h x hx
    exact h x (fun i => (hx i).le)
  · intro h
    -- Coordinates outside s are already required to be on their circles.
    have aux : ∀ s : Finset ι, ∀ x ∈ disc a r,
        (∀ i, i ∉ s → ‖x i - a i‖ = r i) → ‖p x‖ ≤ B := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro x _ he
          exact h x (fun i => he i (by simp))
      | @insert j s hj ih =>
          intro x hx he
          have hg : ‖p (Function.update x j (x j))‖ ≤ B := by
            apply diskStep (g := fun w => p (Function.update x j w))
              (c := a j) (z := x j) (hf x j) (hx j)
            intro w hw
            apply ih (Function.update x j w)
            · intro i
              by_cases hij : i = j
              · subst i
                simpa using hw.le
              · simpa [Function.update_of_ne hij] using hx i
            · intro i hi
              by_cases hij : i = j
              · subst i
                simpa using hw
              · have ho : i ∉ insert j s := by simp [hij, hi]
                simpa [Function.update_of_ne hij] using he i ho
          have e : Function.update x j (x j) = x := by
            funext i
            by_cases hij : i = j
            · subst i
              simp
            · simp [Function.update_of_ne hij]
          simpa only [e] using hg
    intro x hx
    exact aux Finset.univ x hx (fun i hi => False.elim (hi (Finset.mem_univ i)))

inductive PolyFn (ι : Type*) : ((ι → ℂ) → ℂ) → Prop where
  | cn (b : ℂ) : PolyFn ι (fun _ => b)
  | coordFn (i : ι) : PolyFn ι (fun x => x i)
  | add {p q : (ι → ℂ) → ℂ} :
      PolyFn ι p → PolyFn ι q → PolyFn ι (fun x => p x + q x)
  | mul {p q : (ι → ℂ) → ℂ} :
      PolyFn ι p → PolyFn ι q → PolyFn ι (fun x => p x * q x)

private theorem slices [DecidableEq ι] {p : (ι → ℂ) → ℂ} (hp : PolyFn ι p)
    (x : ι → ℂ) (j : ι) :
    Differentiable ℂ (fun w : ℂ => p (Function.update x j w)) := by
  induction hp with
  | cn b => exact differentiable_const b
  | coordFn i =>
      by_cases hij : i = j
      · subst i
        simpa using (differentiable_id : Differentiable ℂ (fun w : ℂ => w))
      · simpa [Function.update_of_ne hij] using
          (differentiable_const (x i) : Differentiable ℂ (fun _ : ℂ => x i))
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

def pHull (K : Set (ι → ℂ)) : Set (ι → ℂ) :=
  {x | ∀ p : (ι → ℂ) → ℂ, PolyFn ι p → ∀ B : ℝ,
    (∀ y ∈ K, ‖p y‖ ≤ B) → ‖p x‖ ≤ B}

theorem pHull_torus [Fintype ι] (a : ι → ℂ) (r : ι → ℝ) :
    pHull (torus a r) = disc a r := by
  classical
  ext x
  constructor
  · intro hx i
    let p : (ι → ℂ) → ℂ := fun y => y i + (-(a i))
    have hp : PolyFn ι p := PolyFn.add (PolyFn.coordFn i) (PolyFn.cn (-(a i)))
    have hb : ∀ y ∈ torus a r, ‖p y‖ ≤ r i := by
      intro y hy
      simpa only [p, sub_eq_add_neg] using (hy i).le
    simpa only [p, sub_eq_add_neg] using hx p hp (r i) hb
  · intro hx p hp B hb
    exact ((bound_iff (a := a) (r := r) (slices hp) B).2 hb) x hx

end PolydiscBoundary

#print axioms PolydiscBoundary.pHull_torus
#print axioms PolydiscBoundary.bound_iff
