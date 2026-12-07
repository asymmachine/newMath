import Mathlib.Tactic

noncomputable section

namespace TCSeriesLead

open PowerSeries

variable {R : Type*} [CommRing R]

def Jet (t : PowerSeries R) (d : ℕ) (c : R) : Prop :=
  (∀ i : ℕ, i < d → coeff i t = 0) ∧ coeff d t = c

def Starts (t : PowerSeries R) (d : ℕ) (c : R) : Prop :=
  Jet t d c ∧ c ≠ 0

private theorem coeffZero (t : PowerSeries R) :
    coeff 0 t = constantCoeff t := by
  first
  | rfl
  | simp <;> done
  | exact?

private theorem shiftAt (u : PowerSeries R) (s d : ℕ) :
    coeff (s + d) (u * X ^ d) = coeff s u := by
  classical
  rw [PowerSeries.coeff_mul]
  calc
    _ = coeff s u * coeff d ((X : PowerSeries R) ^ d) := by
      apply Finset.sum_eq_single (s, d)
      · rintro ⟨i, j⟩ hij hne
        have hsum : i + j = s + d := Finset.mem_antidiagonal.mp hij
        have h : j ≠ d := by
          intro he
          have hi : i = s := by omega
          exact hne (by rw [hi, he])
        simp [PowerSeries.coeff_X_pow, h, Ne.symm h]
      · intro hout
        exact (hout (Finset.mem_antidiagonal.mpr rfl)).elim
    _ = _ := by simp [PowerSeries.coeff_X_pow]

private theorem shiftLt (u : PowerSeries R) {k d : ℕ} (hk : k < d) :
    coeff k (u * X ^ d) = 0 := by
  classical
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  have hsum : i + j = k := Finset.mem_antidiagonal.mp hij
  have h : j ≠ d := by omega
  simp [PowerSeries.coeff_X_pow, h, Ne.symm h]

private theorem jetShift (u : PowerSeries R) (d : ℕ) :
    Jet (u * X ^ d) d (constantCoeff u) := by
  refine ⟨fun _ hi => shiftLt u hi, ?_⟩
  simpa only [Nat.zero_add, coeffZero] using shiftAt u 0 d

/-- No truncation: `u` contains the entire tail of `t`. -/
private theorem factorLow (t : PowerSeries R) (d : ℕ)
    (ht : ∀ i : ℕ, i < d → coeff i t = 0) :
    ∃ u : PowerSeries R, t = u * X ^ d ∧ constantCoeff u = coeff d t := by
  let u : PowerSeries R := PowerSeries.mk fun j => coeff (j + d) t
  refine ⟨u, ?_, ?_⟩
  · apply PowerSeries.ext
    intro k
    by_cases hk : k < d
    · rw [ht k hk, shiftLt u hk]
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, k = j + d := ⟨k - d, by omega⟩
      rw [hj, shiftAt] <;> simp [u]
  · calc
      constantCoeff u = coeff 0 u := (coeffZero u).symm
      _ = _ := by simp [u]

/-- This uses the zero-constant equation, not just admissibility. -/
private theorem c0Subst {g : PowerSeries R} (hs : PowerSeries.HasSubst g)
    (hg0 : constantCoeff g = 0) (t : PowerSeries R) :
    constantCoeff (PowerSeries.subst g t) = constantCoeff t := by
  let c : R := constantCoeff t
  let z : PowerSeries R := c • (1 : PowerSeries R)
  have z0 : constantCoeff z = c := by
    calc
      constantCoeff z = coeff 0 z := (coeffZero z).symm
      _ = c • coeff 0 (1 : PowerSeries R) := by
        change coeff 0 (c • (1 : PowerSeries R)) = _
        rw [map_smul]
      _ = c := by rw [coeffZero, map_one, smul_eq_mul, mul_one]
  have hz : PowerSeries.subst g z = z := by
    first
    | simp only [z, PowerSeries.subst_smul hs, PowerSeries.subst_one] <;> done
    | simp [z, Algebra.smul_def, hs]
  have hl : ∀ i : ℕ, i < 1 → coeff i (t - z) = 0 := by
    intro i hi
    have he : i = 0 := by omega
    simp only [he, coeffZero, map_sub, z0, c, sub_self]
  obtain ⟨w, hw, _⟩ := factorLow (t - z) 1 hl
  have ht : t = w * X + z := by
    apply sub_eq_iff_eq_add.mp
    simpa only [pow_one] using hw
  calc
    constantCoeff (PowerSeries.subst g t) =
        constantCoeff (PowerSeries.subst g (w * X + z)) :=
      congrArg (fun v : PowerSeries R => constantCoeff (PowerSeries.subst g v)) ht
    _ = c := by
      rw [PowerSeries.subst_add hs, PowerSeries.subst_mul hs,
        PowerSeries.subst_X hs, hz, map_add, map_mul, hg0, mul_zero, zero_add, z0]

private theorem substXPow {g : PowerSeries R} (hs : PowerSeries.HasSubst g)
    (m : ℕ) :
    PowerSeries.subst g ((X : PowerSeries R) ^ m) = g ^ m := by
  induction m with
  | zero => simp only [pow_zero, PowerSeries.subst_one]
  | succ m ih =>
    simp only [pow_succ, PowerSeries.subst_mul hs, ih, PowerSeries.subst_X hs]

/-- Ring-level minimum coefficients, including possible cancellation to zero
at the indicated degree in rings with zero divisors. -/
theorem jet_subst {f g : PowerSeries R} {m n : ℕ} {a b : R}
    (hf : Jet f m a) (hg : Jet g n b) (hg0 : constantCoeff g = 0) :
    Jet (PowerSeries.subst g f) (m * n) (a * b ^ m) := by
  have hs : PowerSeries.HasSubst g :=
    PowerSeries.HasSubst.of_constantCoeff_zero hg0
  obtain ⟨u, hu, hu0⟩ := factorLow f m hf.1
  obtain ⟨v, hv, hv0⟩ := factorLow g n hg.1
  have hpow : g ^ m = v ^ m * X ^ (m * n) := by
    rw [hv, mul_pow, ← pow_mul, Nat.mul_comm n m]
  have he : PowerSeries.subst g f =
      (PowerSeries.subst g u * v ^ m) * X ^ (m * n) := by
    calc
      PowerSeries.subst g f = PowerSeries.subst g (u * X ^ m) :=
        congrArg (fun t : PowerSeries R => PowerSeries.subst g t) hu
      _ = PowerSeries.subst g u * g ^ m := by
        rw [PowerSeries.subst_mul hs, substXPow hs]
      _ = _ := by rw [hpow, mul_assoc]
  have hc : constantCoeff (PowerSeries.subst g u * v ^ m) = a * b ^ m := by
    rw [map_mul, map_pow, c0Subst hs hg0 u, hu0, hv0, hf.2, hg.2]
  rw [he, ← hc]
  exact jetShift _ _

/-- Only the inner order must be positive. The domain is needed only in
the proof of the second conjunct of `Starts`. -/
theorem starts_subst [IsDomain R] {f g : PowerSeries R} {m n : ℕ} {a b : R}
    (hf : Starts f m a) (hg : Starts g n b) (hn : 0 < n) :
    Starts (PowerSeries.subst g f) (m * n) (a * b ^ m) := by
  have hg0 : constantCoeff g = 0 := (coeffZero g).symm.trans (hg.1.1 0 hn)
  exact ⟨jet_subst hf.1 hg.1 hg0, mul_ne_zero hf.2 (pow_ne_zero m hg.2)⟩

def iter (f : PowerSeries R) : ℕ → PowerSeries R
  | 0 => X
  | j + 1 => PowerSeries.subst (iter f j) f

def weight (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => weight q j * q + 1

private theorem startsX [Nontrivial R] : Starts (X : PowerSeries R) 1 (1 : R) := by
  refine ⟨?_, one_ne_zero⟩
  simpa only [pow_one, one_mul, map_one] using jetShift (1 : PowerSeries R) 1

theorem starts_iter [IsDomain R] {f : PowerSeries R} {q : ℕ} {a : R}
    (hf : Starts f q a) (hq : 0 < q) (j : ℕ) :
    Starts (iter f j) (q ^ j) (a ^ weight q j) := by
  induction j with
  | zero =>
    simpa only [iter, weight, pow_zero] using (startsX (R := R))
  | succ j ih =>
    have H := starts_subst hf ih (pow_pos hq j)
    have hd : q ^ (j + 1) = q * q ^ j := by rw [pow_succ, Nat.mul_comm]
    have ha : a ^ (weight q j * q + 1) = a * (a ^ weight q j) ^ q := by
      rw [pow_succ, pow_mul, mul_comm]
    change Starts (PowerSeries.subst (iter f j) f) (q ^ (j + 1))
      (a ^ (weight q j * q + 1))
    rw [hd, ha]
    exact H

/-- Interface for the natural actions of a formal group. The conclusion
is about the action indexed by `p^j`, not just a recursively defined series. -/
theorem starts_pPower_action [IsDomain R] (S : ℕ → PowerSeries R)
    {p h : ℕ} {a : R} (hp : 0 < p)
    (oneS : S 1 = X)
    (mulS : ∀ r s : ℕ, S (r * s) = PowerSeries.subst (S s) (S r))
    (hP : Starts (S p) (p ^ h) a) (j : ℕ) :
    Starts (S (p ^ j)) (p ^ (h * j)) (a ^ weight (p ^ h) j) := by
  have e (k : ℕ) : S (p ^ k) = iter (S p) k := by
    induction k with
    | zero => simpa only [pow_zero, iter] using oneS
    | succ k ih =>
      change S (p ^ (k + 1)) = PowerSeries.subst (iter (S p) k) (S p)
      rw [pow_succ', mulS p (p ^ k), ih]
  rw [e j, pow_mul]
  exact starts_iter hP (pow_pos hp h) j

end TCSeriesLead
