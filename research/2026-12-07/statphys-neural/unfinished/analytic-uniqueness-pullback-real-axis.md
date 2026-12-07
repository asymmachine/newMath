Let \(s_n=1/(n+1)\), viewed in \(\mathbb C\). Restriction to \(\{s_n:n\in\mathbb N\}\) determines an entire function, even if one discards finitely many samples. Consequently, pullback along \(\mathbb R\hookrightarrow\mathbb C\) is injective on entire functions.

The filter distinction is essential. The sequence tends to `𝓝[≠] (0 : ℂ)`: it tends to zero and avoids zero. Thus eventual agreement **along the sequence** implies *frequent* agreement in the punctured neighborhood filter. It does not, by topology alone, imply eventual agreement in `𝓝 0`. The step that gives the latter is `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero` applied to \(f-g\). Then `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` propagates the resulting germ equality to all of \(\mathbb C\).

Here is the standalone source targeting Lean 4.33.1 with Mathlib. No compilation log is available; I do not claim a checked build.

```lean
import Mathlib

open Filter Set
open scoped Topology

namespace RealAxisUniqueness

/-- Frequent agreement off `a` gives equality of ordinary germs at `a`.
The filters in the hypothesis and conclusion are different. -/
theorem germ_eq_of_frequent
    {f g : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (h : ∃ᶠ z in 𝓝[≠] a, f z = g z) :
    f =ᶠ[𝓝 a] g := by
  have hd : AnalyticAt ℂ (fun z => f z - g z) a := hf.sub hg
  rcases hd.eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · filter_upwards [hz] with z he
    exact sub_eq_zero.mp he
  · exfalso
    apply h
    filter_upwards [hn] with z he
    exact fun e => he (sub_eq_zero.mpr e)

/-- The full function theorem, with entire expressed as complex differentiability
on the whole plane. -/
theorem entire_eq_of_frequent
    {f g : ℂ → ℂ} {a : ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∃ᶠ z in 𝓝[≠] a, f z = g z) :
    f = g := by
  have hfU : AnalyticOnNhd ℂ f (Set.univ : Set ℂ) :=
    hf.differentiableOn.analyticOnNhd isOpen_univ
  have hgU : AnalyticOnNhd ℂ g (Set.univ : Set ℂ) :=
    hg.differentiableOn.analyticOnNhd isOpen_univ
  have ha : a ∈ (Set.univ : Set ℂ) := Set.mem_univ a
  have hloc : f =ᶠ[𝓝 a] g :=
    germ_eq_of_frequent (hfU a ha) (hgU a ha) h
  have hall : Set.EqOn f g (Set.univ : Set ℂ) :=
    hfU.eqOn_of_preconnected_of_eventuallyEq hgU isPreconnected_univ ha hloc
  funext z
  exact hall (Set.mem_univ z)

/-- The positive reciprocal sequence `1, 1/2, 1/3, ...`.
Taking the reciprocal in `ℝ` makes its inclusion in the real axis explicit. -/
noncomputable def sample (n : ℕ) : ℂ :=
  ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)

theorem sample_ne_zero (n : ℕ) : sample n ≠ 0 := by
  have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  intro e
  have he : 1 / ((n : ℝ) + 1) = 0 := congrArg Complex.re e
  exact hp.ne' he

theorem sample_tendsto_punctured :
    Tendsto sample atTop (𝓝[≠] (0 : ℂ)) := by
  have hr : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Tendsto sample atTop (𝓝 (0 : ℂ)) := by
    simpa only [sample, Function.comp_def, Complex.ofReal_zero] using
      ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hr)
  have hmem : ∀ᶠ n : ℕ in atTop, sample n ∈ ({(0 : ℂ)}ᶜ : Set ℂ) :=
    Eventually.of_forall fun n => by simpa using sample_ne_zero n
  rw [nhdsWithin, tendsto_inf, tendsto_principal]
  exact ⟨hc, hmem⟩

/-- If `P` holds on a tail of the samples, every punctured neighborhood of
zero meets `P`. It need not be the case that `P` contains such a neighborhood. -/
theorem frequent_of_sample_tail {P : ℂ → Prop}
    (hp : ∀ᶠ n : ℕ in atTop, P (sample n)) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), P z := by
  intro hnot
  have hn : ∀ᶠ n : ℕ in atTop, ¬ P (sample n) :=
    sample_tendsto_punctured.eventually hnot
  obtain ⟨n, hy, hny⟩ := (hp.and hn).exists
  exact hny hy

/-- Zero is an accumulation point of the range, not just a point in its
closure witnessed by a sample equal to zero. -/
theorem sample_accumulates_at_zero :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Set.range sample := by
  apply frequent_of_sample_tail
  exact Eventually.of_forall fun n => ⟨n, rfl⟩

theorem entire_eq_of_eventuallyEq_samples
    {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : (f ∘ sample) =ᶠ[atTop] (g ∘ sample)) :
    f = g := by
  apply entire_eq_of_frequent (a := 0) hf hg
  exact frequent_of_sample_tail (P := fun z => f z = g z) h

theorem entire_eq_of_samples
    {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ n : ℕ, f (sample n) = g (sample n)) :
    f = g :=
  entire_eq_of_eventuallyEq_samples hf hg (Eventually.of_forall h)

theorem entire_eq_of_real
    {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ x : ℝ, f (x : ℂ) = g (x : ℂ)) :
    f = g :=
  entire_eq_of_samples hf hg (fun n => h (1 / ((n : ℝ) + 1)))

abbrev Entire := {f : ℂ → ℂ // Differentiable ℂ f}

/-- Fixed-map pullback, with its values bundled as actual continuous functions
on the real line. -/
noncomputable def realPullback (F : Entire) : ContinuousMap ℝ ℂ :=
  ⟨fun x => F.val (x : ℂ), F.property.continuous.comp Complex.continuous_ofReal⟩

theorem realPullback_injective : Function.Injective realPullback := by
  intro F G h
  apply Subtype.ext
  apply entire_eq_of_real F.property G.property
  intro x
  exact congrArg (fun u : ContinuousMap ℝ ℂ => u x) h

theorem realAxis_not_dense : ¬ DenseRange (fun x : ℝ => (x : ℂ)) := by
  intro hd
  have hc : IsClosed {z : ℂ | z.im = 0} :=
    isClosed_eq Complex.continuous_im continuous_const
  have hs : Set.range (fun x : ℝ => (x : ℂ)) ⊆ {z : ℂ | z.im = 0} := by
    rintro z ⟨x, rfl⟩
    rfl
  have hi : Complex.I.im = 0 := (closure_minimal hs hc) (hd Complex.I)
  simpa using hi

theorem sample_not_dense : ¬ DenseRange sample := by
  intro hd
  apply realAxis_not_dense
  have hs : Set.range sample ⊆ Set.range (fun x : ℝ => (x : ℂ)) := by
    rintro z ⟨n, rfl⟩
    exact ⟨1 / ((n : ℝ) + 1), rfl⟩
  intro z
  exact (closure_mono hs) (hd z)

end RealAxisUniqueness
```

**Why this does not characterize density.** The continuous function \(b:\mathbb C\to\mathbb C\), \(b(z)=\operatorname{Im}(z)\) viewed in \(\mathbb C\), vanishes on the axis but satisfies \(b(i)=1\). Thus restriction on the *same image* fails to be injective for continuous functions. For entire functions the isolated-zeros alternative rules out precisely this behavior. Unlike `TauCeti.holomorphicStructureSheaf.restrictAlgHom_injective_of_isPreconnected` in the supplied diff, the argument cannot start by choosing a nonempty **open** subset of agreement: the axis contains none. Nor is `realPullback` an instance of the PR's complex-manifold `precompTopAlgHom` with source \(\mathbb R\); its codomain here is \(C(\mathbb R,\mathbb C)\).

**Why Stein faithfulness differs.** `TauCeti.holomorphicStructureSheaf.precompTopAlgHom_injective_of_isSteinManifold` varies the **map** and tests all sections: \(p^*=q^*\Rightarrow p=q\). Here the map \(j\) is fixed and the **sections** vary: \(j^*F=j^*G\Rightarrow F=G\). Even for the Stein target \(\mathbb C\), take the constant holomorphic map \(p:\mathbb C\to\mathbb C\) with value zero. Its pullback kills the nonzero coordinate function \(z\mapsto z\), so that fixed pullback is not injective. Nevertheless, testing two maps into \(\mathbb C\) on the coordinate function alone distinguishes them whenever they differ.