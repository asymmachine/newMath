import Mathlib.Tactic
import Mathlib.Analysis.Complex.AbsMax

open Metric Set

namespace FaceCircle

theorem disk_bound (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (c : ℂ) (r B : ℝ)
    (hb : ∀ w ∈ sphere c r, ‖g w‖ ≤ B)
    {z : ℂ} (hz : z ∈ closedBall c r) : ‖g z‖ ≤ B := by
  rcases eq_or_ne r 0 with h | h
  · subst r
    apply hb z
    simpa only [Metric.sphere_zero, Metric.closedBall_zero] using hz
  · exact Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := ball c r) isBounded_ball hg.diffContOnCl
      (by rwa [frontier_ball c h]) ((closure_ball c h).symm ▸ hz)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem entire_slice {f : (ι → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (x : ι → ℂ) (i : ι) :
    Differentiable ℂ (fun w : ℂ => f (Function.update x i w)) := by
  have hu : Differentiable ℂ (fun w : ℂ => Function.update x i w) := by
    apply differentiable_pi.2
    intro j
    by_cases h : j = i
    · subst j
      simpa [Function.update] using
        (differentiable_id : Differentiable ℂ (fun w : ℂ => w))
    · simpa [Function.update, h] using
        (differentiable_const (x j) :
          Differentiable ℂ (fun _ : ℂ => x j))
  exact hf.comp hu

theorem pi_bound (a : ι → ℂ) (r : ι → ℝ) (f : (ι → ℂ) → ℂ) (B : ℝ)
    (hsep : ∀ (x : ι → ℂ) (i : ι),
      Differentiable ℂ (fun w : ℂ => f (Function.update x i w)))
    (hT : ∀ x : ι → ℂ,
      (∀ i, x i ∈ sphere (a i) (r i)) → ‖f x‖ ≤ B) :
    ∀ x : ι → ℂ, (∀ i, x i ∈ closedBall (a i) (r i)) → ‖f x‖ ≤ B := by
  -- s indexes the coordinates already extended to closed discs.
  have mixed : ∀ s : Finset ι, ∀ x : ι → ℂ,
      (∀ i ∈ s, x i ∈ closedBall (a i) (r i)) →
      (∀ i, i ∉ s → x i ∈ sphere (a i) (r i)) →
      ‖f x‖ ≤ B := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro x _ hs
        exact hT x (fun i => hs i (by simp))
    | @insert i s his ih =>
        intro x hd hs
        have hb : ∀ w ∈ sphere (a i) (r i),
            ‖f (Function.update x i w)‖ ≤ B := by
          intro w hw
          apply ih (Function.update x i w)
          · intro j hj
            have hji : j ≠ i := by
              intro e
              subst j
              exact his hj
            have hj' : j ∈ insert i s := by simp [hj]
            simpa [Function.update, hji] using hd j hj'
          · intro j hj
            by_cases e : j = i
            · subst j
              simpa [Function.update] using hw
            · have hj' : j ∉ insert i s := by simp [e, hj]
              simpa [Function.update, e] using hs j hj'
        have he : Function.update x i (x i) = x := by
          funext j
          by_cases e : j = i
          · subst j
            simp [Function.update]
          · simp [Function.update, e]
        have hh := disk_bound (fun w : ℂ => f (Function.update x i w))
          (hsep x i) (a i) (r i) B hb (z := x i) (hd i (by simp))
        simpa only [he] using hh
  intro x hx
  exact mixed Finset.univ x (fun i _ => hx i)
    (fun i hi => (hi (Finset.mem_univ i)).elim)

end FaceCircle

#print axioms FaceCircle.disk_bound
#print axioms FaceCircle.pi_bound
