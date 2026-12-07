import UniformHalfUp

/-
Woomou scope: exact nonzero two-cycle, a finite-chain antitone-map core,
and the full eventual period-one-or-two classification for Δ > 0 and
-1 < a < 0. The fixed point is uniquely zero. The general proof constructs
a finite invariant lattice set; it does not infer digital zero convergence
from continuous contraction. “Period two” in the eventual-periodicity
theorems means period dividing two.
-/

namespace Woomou.DiscreteDynamics

private theorem finite_rising_sequence_step_eq
    {α : Type*} [LinearOrder α] [Fintype α]
    (u : ℕ → α) (hu : ∀ n, u n ≤ u (n + 1)) :
    ∃ n, u (n + 1) = u n := by
  classical
  let s : Finset α :=
    Finset.univ.filter (fun y => ∃ n : ℕ, u n = y)
  have hmem (n : ℕ) : u n ∈ s := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨n, rfl⟩⟩
  have hs : s.Nonempty := ⟨u 0, hmem 0⟩
  obtain ⟨N, hN⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  refine ⟨N, le_antisymm ?_ (hu N)⟩
  calc
    u (N + 1) ≤ s.max' hs :=
      Finset.le_max' s (u (N + 1)) (hmem (N + 1))
    _ = u N := hN.symm

private theorem finite_monotone_hits_fixed_of_le
    {α : Type*} [LinearOrder α] [Fintype α]
    (g : α → α) (hg : Monotone g) (x : α)
    (hx : x ≤ g x) :
    ∃ N : ℕ, (g^[N + 1]) x = (g^[N]) x := by
  refine finite_rising_sequence_step_eq
    (fun n => (g^[n]) x) ?_
  intro n
  induction n with
  | zero =>
      exact hx
  | succ n ih =>
      simpa only [Function.iterate_succ_apply'] using hg ih

private theorem finite_falling_sequence_step_eq
    {α : Type*} [LinearOrder α] [Fintype α]
    (u : ℕ → α) (hu : ∀ n, u (n+1) ≤ u n) :
    ∃ n, u (n+1)=u n := by
  classical
  let s : Finset α := Finset.univ.filter (fun y => ∃ n : ℕ, u n=y)
  have hmem (n : ℕ) : u n ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨n,rfl⟩⟩
  have hs : s.Nonempty := ⟨u 0,hmem 0⟩
  obtain ⟨N,hN⟩ := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  refine ⟨N,le_antisymm (hu N) ?_⟩
  calc
    u N = s.min' hs := hN
    _ ≤ u (N+1) := Finset.min'_le s (u (N+1)) (hmem (N+1))

/-- Every orbit of a monotone self-map of a finite chain reaches a fixed point. -/
theorem finite_monotone_hits_fixed
    {α : Type*} [LinearOrder α] [Fintype α]
    (g : α → α) (hg : Monotone g) (x : α) :
    ∃ N : ℕ, (g^[N + 1]) x = (g^[N]) x := by
  rcases le_total x (g x) with hx | hx
  · exact finite_monotone_hits_fixed_of_le g hg x hx
  · apply finite_falling_sequence_step_eq (fun n => (g^[n]) x)
    intro n
    induction n with
    | zero => exact hx
    | succ n ih => simpa only [Function.iterate_succ_apply'] using hg ih

/-- A two-step equality propagates along the entire remaining orbit. -/
theorem two_step_eq_tail
    {α : Type*} (f : α → α) (x : α) {N : ℕ}
    (hN : (f^[N + 2]) x = (f^[N]) x) :
    ∀ n : ℕ, (f^[N + n + 2]) x = (f^[N + n]) x := by
  have h : ∀ n : ℕ,
      (f^[N + 2 + n]) x = (f^[N + n]) x := by
    intro n
    induction n with
    | zero =>
        simpa only [Nat.add_zero] using hN
    | succ n ih =>
        simpa only [Nat.add_succ, Function.iterate_succ_apply']
          using congrArg f ih
  intro n
  have hindex : N + 2 + n = N + n + 2 := by omega
  simpa only [hindex] using h n

/--
Every orbit of an antitone self-map of a finite linearly ordered type
is eventually periodic with period dividing two.
-/
theorem finite_antitone_eventually_period_two
    {α : Type*} [LinearOrder α] [Fintype α]
    (f : α → α) (hf : Antitone f) (x : α) :
    ∃ N : ℕ, ∀ n : ℕ,
      (f^[N + n + 2]) x = (f^[N + n]) x := by
  let g : α → α := fun y => f (f y)
  have hg : Monotone g := by
    intro y z hyz
    exact hf (hf hyz)
  obtain ⟨m, hm⟩ := finite_monotone_hits_fixed g hg x
  have heven (n : ℕ) :
      (g^[n]) x = (f^[2 * n]) x := by
    induction n with
    | zero =>
        rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        change f (f ((f^[2 * n]) x)) = (f^[2 * (n + 1)]) x
        rw [Nat.mul_succ]
        simp only [Function.iterate_succ_apply']
  have hstart :
      (f^[2 * m + 2]) x = (f^[2 * m]) x := by
    simpa only [heven, Nat.mul_succ] using hm
  exact ⟨2 * m, two_step_eq_tail f x hstart⟩

end Woomou.DiscreteDynamics

namespace Woomou.HalfUp

/-- Woomou's quantized linear update, using the existing half-up quantizer. -/
noncomputable def T (Δ a x : ℝ) : ℝ :=
  Q Δ (a * x)

/-- A nonpositive gain makes the quantized update antitone. -/
theorem T_antitone
    {Δ a : ℝ} (hΔ : 0 < Δ) (ha : a ≤ 0) :
    Antitone (T Δ a) := by
  intro x y hxy
  change Q Δ (a * y) ≤ Q Δ (a * x)
  exact Q_monotone hΔ (mul_le_mul_of_nonpos_left hxy ha)

/-- The quantization error gives a global magnitude bound for one update. -/
theorem T_abs_le
    {Δ a : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    |T Δ a x| ≤ |a| * |x| + Δ / 2 := by
  calc
    |T Δ a x| = |(T Δ a x - a * x) + a * x| := by
      rw [sub_add_cancel]
    _ ≤ |T Δ a x - a * x| + |a * x| := abs_add_le _ _
    _ ≤ Δ / 2 + |a * x| :=
      add_le_add (abs_error hΔ (a * x)) le_rfl
    _ = |a| * |x| + Δ / 2 := by
      rw [abs_mul]
      ring

theorem T_zero
    {Δ a : ℝ} (hΔ : 0 < Δ) :
    T Δ a 0 = 0 := by
  simpa [T] using (Q_lattice hΔ (0 : ℤ))

/-- For every nonpositive gain, zero is the unique fixed point. -/
theorem T_fixed_iff
    {Δ a x : ℝ} (hΔ : 0 < Δ) (ha : a ≤ 0) :
    T Δ a x = x ↔ x = 0 := by
  constructor
  · intro hx
    rcases le_total x 0 with hx0 | h0x
    · have h := T_antitone hΔ ha hx0
      rw [T_zero (a := a) hΔ, hx] at h
      exact le_antisymm hx0 h
    · have h := T_antitone hΔ ha h0x
      rw [T_zero (a := a) hΔ, hx] at h
      exact le_antisymm h h0x
  · rintro rfl
    exact T_zero hΔ

/-- The exact half-up cells give the two swaps, without an error approximation. -/
theorem T_swaps
    {Δ a : ℝ} (hΔ : 0 < Δ)
    (ha₁ : -1 < a) (ha₂ : a < -(1 / 2 : ℝ)) :
    T Δ a Δ = -Δ ∧ T Δ a (-Δ) = Δ := by
  have hl : (-1 : ℝ) * Δ < a * Δ :=
    mul_lt_mul_of_pos_right ha₁ hΔ
  have hu : a * Δ < (-(1 / 2 : ℝ)) * Δ :=
    mul_lt_mul_of_pos_right ha₂ hΔ
  have hcneg : code Δ (a * Δ) = -1 := by
    apply (code_cell hΔ (a * Δ) (-1)).2
    norm_num only [Int.cast_neg, Int.cast_one]
    constructor <;> nlinarith only [hl, hu, hΔ]
  have hcpos : code Δ (a * (-Δ)) = 1 := by
    apply (code_cell hΔ (a * (-Δ)) 1).2
    norm_num only [Int.cast_one]
    constructor <;> nlinarith only [hl, hu, hΔ]
  constructor
  · change Δ * (code Δ (a * Δ) : ℝ) = -Δ
    rw [hcneg]
    norm_num
  · change Δ * (code Δ (a * (-Δ)) : ℝ) = Δ
    rw [hcpos]
    norm_num

theorem T_cycle_distinct
    {Δ : ℝ} (hΔ : 0 < Δ) :
    Δ ≠ -Δ := by
  intro h
  linarith

/--
Every point of `{Δ, -Δ}` has exact period two:
the second update returns it, and the first update does not fix it.
-/
theorem T_exact_period_two_on_cycle
    {Δ a x : ℝ} (hΔ : 0 < Δ)
    (ha₁ : -1 < a) (ha₂ : a < -(1 / 2 : ℝ))
    (hx : x ∈ ({Δ, -Δ} : Set ℝ)) :
    T Δ a (T Δ a x) = x ∧ T Δ a x ≠ x := by
  obtain ⟨hp, hn⟩ := T_swaps hΔ ha₁ ha₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · constructor
    · rw [hp, hn]
    · rw [hp]
      intro h
      linarith
  · constructor
    · rw [hn, hp]
    · rw [hn]
      intro h
      linarith

theorem T_no_fixed_on_cycle
    {Δ a x : ℝ} (hΔ : 0 < Δ)
    (ha₁ : -1 < a) (ha₂ : a < -(1 / 2 : ℝ))
    (hx : x ∈ ({Δ, -Δ} : Set ℝ)) :
    T Δ a x ≠ x :=
  (T_exact_period_two_on_cycle hΔ ha₁ ha₂ hx).2

/--
Finite invariant-set specialization of the finite-chain antitone theorem.
No lower bound on the nonpositive gain is needed for this conditional result.
-/
theorem T_eventually_period_two_on_finset
    {Δ a : ℝ} (hΔ : 0 < Δ) (ha : a ≤ 0)
    (s : Finset ℝ)
    (hclosure : ∀ y ∈ s, T Δ a y ∈ s)
    {x : ℝ} (hx : x ∈ s) :
    ∃ N : ℕ, ∀ n : ℕ,
      ((T Δ a)^[N + n + 2]) x =
        ((T Δ a)^[N + n]) x := by
  classical
  let f : {y : ℝ // y ∈ s} → {y : ℝ // y ∈ s} :=
    fun y => ⟨T Δ a y.val, hclosure y.val y.property⟩
  let x₀ : {y : ℝ // y ∈ s} := ⟨x, hx⟩
  have hf : Antitone f := by
    intro u v huv
    change T Δ a (v : ℝ) ≤ T Δ a (u : ℝ)
    exact T_antitone hΔ ha huv
  have hcast (n : ℕ) :
      (((f^[n]) x₀ : {y : ℝ // y ∈ s}) : ℝ) =
        ((T Δ a)^[n]) x := by
    induction n with
    | zero =>
        rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change T Δ a (((f^[n]) x₀ : {y : ℝ // y ∈ s}) : ℝ) =
          T Δ a (((T Δ a)^[n]) x)
        exact congrArg (T Δ a) ih
  obtain ⟨N, hN⟩ :=
    Woomou.DiscreteDynamics.finite_antitone_eventually_period_two f hf x₀
  refine ⟨N, fun n => ?_⟩
  have h := congrArg
    (fun y : {y : ℝ // y ∈ s} => (y : ℝ)) (hN n)
  simpa only [hcast] using h

/--
For `-1 < a < 0`, every real initial state has an eventually
periodic orbit with period dividing two.

After its first update the state lies on the quantization lattice.
A sufficiently large symmetric finite lattice interval is invariant.
-/
theorem T_eventually_period_two
    {Δ a : ℝ} (hΔ : 0 < Δ)
    (ha₁ : -1 < a) (ha₀ : a < 0) (x : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ,
      ((T Δ a)^[N + n + 2]) x =
        ((T Δ a)^[N + n]) x := by
  classical
  let c : ℤ := code Δ (a * x)
  let r : ℝ := (1 / 2 : ℝ) / (1 + a)
  obtain ⟨M, hM⟩ := exists_nat_gt (max |(c : ℝ)| r)
  have hcoef : 0 < 1 + a := by linarith
  have hcM : |(c : ℝ)| ≤ (M : ℝ) :=
    (le_max_left _ _).trans hM.le
  have hrM : r ≤ (M : ℝ) :=
    (le_max_right _ _).trans hM.le
  have hsize : (1 / 2 : ℝ) ≤ (1 + a) * (M : ℝ) := by
    have h := (div_le_iff₀ hcoef).mp hrM
    nlinarith only [h]

  have htrap : ∀ y : ℝ, |y| ≤ (M : ℝ) * Δ →
      |T Δ a y| ≤ (M : ℝ) * Δ := by
    intro y hy
    have hmult :=
      mul_le_mul_of_nonneg_left hy (neg_nonneg.mpr ha₀.le)
    have hmargin :=
      mul_le_mul_of_nonneg_right hsize hΔ.le
    calc
      |T Δ a y| ≤ |a| * |y| + Δ / 2 := T_abs_le hΔ y
      _ = (-a) * |y| + Δ / 2 := by rw [abs_of_neg ha₀]
      _ ≤ (-a) * ((M : ℝ) * Δ) + Δ / 2 :=
        add_le_add hmult le_rfl
      _ ≤ (M : ℝ) * Δ := by
        nlinarith only [hmargin]

  let s : Finset ℝ :=
    (Finset.Icc (-(M : ℤ)) (M : ℤ)).image
      (fun k : ℤ => Δ * (k : ℝ))

  have index_mem {z : ℝ}
      (hz : |Q Δ z| ≤ (M : ℝ) * Δ) :
      code Δ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    have hprod :
        Δ * |(code Δ z : ℝ)| ≤ Δ * (M : ℝ) := by
      calc
        Δ * |(code Δ z : ℝ)| = |Q Δ z| := by
          rw [Q, abs_mul, abs_of_pos hΔ]
        _ ≤ (M : ℝ) * Δ := hz
        _ = Δ * (M : ℝ) := mul_comm _ _
    have hidx : |(code Δ z : ℝ)| ≤ (M : ℝ) :=
      (mul_le_mul_iff_right₀ hΔ).mp hprod
    apply Finset.mem_Icc.mpr
    constructor
    · have hlow := (abs_le.mp hidx).1
      exact_mod_cast hlow
    · have hupp := (abs_le.mp hidx).2
      exact_mod_cast hupp

  have hcI : c ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    apply Finset.mem_Icc.mpr
    constructor
    · have hlow := (abs_le.mp hcM).1
      exact_mod_cast hlow
    · have hupp := (abs_le.mp hcM).2
      exact_mod_cast hupp

  have hx : T Δ a x ∈ s := by
    exact Finset.mem_image.mpr ⟨c, hcI, rfl⟩

  have hs : ∀ y ∈ s, T Δ a y ∈ s := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    have hkreal : |(k : ℝ)| ≤ (M : ℝ) := by
      rcases Finset.mem_Icc.mp hk with ⟨hkl, hku⟩
      apply abs_le.mpr
      constructor
      · exact_mod_cast hkl
      · exact_mod_cast hku
    have hybound : |Δ * (k : ℝ)| ≤ (M : ℝ) * Δ := by
      rw [abs_mul, abs_of_pos hΔ]
      have h := mul_le_mul_of_nonneg_left hkreal hΔ.le
      nlinarith only [h]
    have ht := htrap (Δ * (k : ℝ)) hybound
    apply Finset.mem_image.mpr
    refine ⟨code Δ (a * (Δ * (k : ℝ))), index_mem ht, ?_⟩
    rfl

  obtain ⟨N, hN⟩ :=
    T_eventually_period_two_on_finset hΔ ha₀.le s hs hx
  refine ⟨N + 1, fun n => ?_⟩
  have hleft : N + 1 + n + 2 = (N + n + 2) + 1 := by omega
  have hright : N + 1 + n = (N + n) + 1 := by omega
  simpa only [hleft, hright, Function.iterate_succ_apply] using hN n

/--
Complete eventual classification: the orbit reaches either the unique
fixed point zero or a point of exact period two. The displayed tail
identity supplies eventual periodicity for all subsequent times.
-/
theorem T_eventual_zero_or_exact_two
    {Δ a : ℝ} (hΔ : 0 < Δ)
    (ha₁ : -1 < a) (ha₀ : a < 0) (x : ℝ) :
    ∃ N : ℕ,
      (((T Δ a)^[N]) x = 0 ∨
        (T Δ a (T Δ a (((T Δ a)^[N]) x)) =
            ((T Δ a)^[N]) x ∧
          T Δ a (((T Δ a)^[N]) x) ≠ ((T Δ a)^[N]) x)) ∧
      (∀ n : ℕ,
        ((T Δ a)^[N + n + 2]) x =
          ((T Δ a)^[N + n]) x) := by
  obtain ⟨N, hN⟩ := T_eventually_period_two hΔ ha₁ ha₀ x
  refine ⟨N, ?_, hN⟩
  by_cases hz : ((T Δ a)^[N]) x = 0
  · exact Or.inl hz
  · right
    constructor
    · simpa only [Nat.add_zero, Function.iterate_succ_apply']
        using hN 0
    · intro hfix
      exact hz ((T_fixed_iff hΔ ha₀.le).mp hfix)

end Woomou.HalfUp

#print axioms Woomou.DiscreteDynamics.finite_monotone_hits_fixed
#print axioms Woomou.DiscreteDynamics.two_step_eq_tail
#print axioms Woomou.DiscreteDynamics.finite_antitone_eventually_period_two

#print axioms Woomou.HalfUp.T_antitone
#print axioms Woomou.HalfUp.T_abs_le
#print axioms Woomou.HalfUp.T_zero
#print axioms Woomou.HalfUp.T_fixed_iff
#print axioms Woomou.HalfUp.T_swaps
#print axioms Woomou.HalfUp.T_cycle_distinct
#print axioms Woomou.HalfUp.T_exact_period_two_on_cycle
#print axioms Woomou.HalfUp.T_no_fixed_on_cycle
#print axioms Woomou.HalfUp.T_eventually_period_two_on_finset
#print axioms Woomou.HalfUp.T_eventually_period_two
#print axioms Woomou.HalfUp.T_eventual_zero_or_exact_two