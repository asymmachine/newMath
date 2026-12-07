The \(p^3\) test **alone** implies \(p^2\mid a-t\) once both recurrences hold. Thus the two coefficients can be tested separately, but their divisibility conditions are not logically independent: the \(p^3\) test implies the \(p^2\) test. The Lean statement `eq_of_asd23` retains the requested interface; its unused `_h2` is intentional.

```lean
import Mathlib

namespace ASDTrace

/-- A factor not divisible by `p` can be stripped from a divisibility
    test modulo any power of `p`. -/
private theorem strip_factor {p b : ℤ} (hp : Prime p) (hb : ¬ p ∣ b)
    (n : ℕ) : ∀ x : ℤ, p ^ n ∣ x * b → p ^ n ∣ x := by
  induction n with
  | zero =>
      intro x _
      simp
  | succ n ih =>
      intro x h
      obtain ⟨v, hv⟩ := h
      have h' : x * b = p * (p ^ n * v) := by
        rw [hv, pow_succ]; ring
      obtain ⟨y, hy⟩ :=
        (hp.dvd_mul.mp (show p ∣ x * b from ⟨_, h'⟩)).resolve_right hb
      have hyb : p ^ n ∣ y * b := by
        refine ⟨v, ?_⟩
        apply mul_left_cancel₀ hp.ne_zero
        simpa only [hy, mul_assoc] using h'
      obtain ⟨z, hz⟩ := ih y hyb
      exact ⟨z, by rw [hy, hz, pow_succ]; ring⟩

/-- The third-coefficient test determines `a` modulo `p²`,
    with no ordinarity or size hypothesis. -/
theorem sq_dvd_sub_of_asd3 {p a t a2 a3 : ℤ} (hp : Prime p)
    (r2 : a2 = a * a - p) (r3 : a3 = a * a2 - p * a)
    (h3 : p ^ 3 ∣ a3 - t * a2 + p * a) :
    p ^ 2 ∣ a - t := by
  obtain ⟨v, hv⟩ := h3
  have h : (a - t) * a2 = p ^ 3 * v := by
    rw [r3] at hv
    linear_combination hv
  by_cases ha : p ∣ a
  · -- Supersingular case: strip exactly one `p` from `a2`.
    obtain ⟨k, hk⟩ := ha
    have hr : a2 = p * (p * k ^ 2 - 1) := by
      rw [r2, hk]; ring
    have hc : (a - t) * (p * k ^ 2 - 1) = p ^ 2 * v := by
      apply mul_left_cancel₀ hp.ne_zero
      rw [hr] at h
      linear_combination h
    -- `-(p*k² + 1)` is an inverse of `p*k² - 1` modulo `p²`.
    refine ⟨(a - t) * k ^ 4 - (p * k ^ 2 + 1) * v, ?_⟩
    linear_combination -(p * k ^ 2 + 1) * hc
  · -- Ordinary case: all three powers of `p` divide `a - t`.
    have hb : ¬ p ∣ a2 := by
      intro hbad
      have haa : p ∣ a * a := by
        simpa only [r2, sub_add_cancel] using
          (Int.dvd_add hbad (dvd_refl p))
      exact (hp.dvd_mul.mp haa).elim ha ha
    have hcube : p ^ 3 ∣ a - t :=
      strip_factor hp hb 3 (a - t) ⟨v, h⟩
    exact (show p ^ 2 ∣ p ^ 3 from ⟨p, by ring⟩).trans hcube

/-- The requested two-test integer criterion. -/
theorem eq_of_asd23 {p a t a2 a3 : ℤ} (hp : Prime p)
    (r2 : a2 = a * a - p) (r3 : a3 = a * a2 - p * a)
    (_h2 : p ^ 2 ∣ a2 - t * a + p)
    (h3 : p ^ 3 ∣ a3 - t * a2 + p * a)
    (hsize : |a| + |t| < p ^ 2) :
    a = t := by
  obtain ⟨k, hk⟩ := sq_dvd_sub_of_asd3 hp r2 r3 h3
  have hdabs : p ^ 2 ∣ |a - t| :=
    ⟨|k|, by rw [hk, abs_mul, abs_of_nonneg (sq_nonneg p)]⟩
  have hsmall : |a - t| < p ^ 2 := calc
    |a - t| ≤ |a| + |t| := by
      simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le a (-t))
    _ < p ^ 2 := hsize
  apply sub_eq_zero.mp
  by_contra hne
  exact (not_le_of_gt hsmall) (Int.le_of_dvd (abs_pos.mpr hne) hdabs)

end ASDTrace
```

**Why two powers survive.** Put \(d=a-t\). The recurrences turn the test numerators into \(da\) and \(d(a^2-p)\), respectively. If \(p\nmid a\), then \(p\nmid a^2-p\), so Euclid’s lemma puts all three powers of \(p\) into \(d\). If \(a=pk\), then \(a^2-p=p(pk^2-1)\): the second factor is \(-1\bmod p\), so **exactly one** power is lost. In both cases \(p^2\mid d\), which implies the first test \(p^2\mid da\). The size bound then gives \(|d|<p^2\), forcing \(d=0\).

The exponents matter. For any positive prime \(p\), take \(a=0,\ t=p\). The numerators are \(0\) and \(p^2\), and the strict size bound holds, yet \(a\ne t\). Thus lowering the third-coefficient modulus to \(p^2\) fails even with the first test. Taking \(t=p^2\) instead passes both original tests and shows that the size inequality cannot be weakened to `≤`.

This is conditional integer arithmetic: it does not establish either integrality test for a particular logarithm. I had no live API or Lean runner in this session, so the script is not reported as build-checked; the local check is `lake env lean ASDTrace.lean`.