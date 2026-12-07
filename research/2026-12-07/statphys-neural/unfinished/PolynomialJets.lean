import Mathlib.Tactic

open Polynomial
open scoped Polynomial BigOperators

namespace TauCeti.PolynomialJets

noncomputable section

section Bezout

variable {R ι : Type*} [CommRing R]

private theorem swapBez {p q : R} (h : IsCoprime p q) : IsCoprime q p := by
  obtain ⟨s, t, he⟩ := h
  exact ⟨t, s, (add_comm _ _).trans he⟩

theorem mulBez {p q r : R} (hp : IsCoprime p r) (hq : IsCoprime q r) :
    IsCoprime (p * q) r := by
  obtain ⟨s, t, hs⟩ := hp
  obtain ⟨u, v, hu⟩ := hq
  refine ⟨s * u, t + s * p * v, ?_⟩
  calc
    _ = s * p * (u * q + v * r) + t * r := by ring
    _ = 1 := by rw [hu, mul_one, hs]

theorem powLeftBez {p q : R} (h : IsCoprime p q) (m : ℕ) :
    IsCoprime (p ^ m) q := by
  induction m with
  | zero => exact ⟨1, 0, by simp⟩
  | succ m ih =>
      rw [pow_succ]
      exact mulBez ih h

theorem powersBez {p q : R} (h : IsCoprime p q) (m n : ℕ) :
    IsCoprime (p ^ m) (q ^ n) :=
  swapBez (powLeftBez (swapBez (powLeftBez h m)) n)

theorem glueTwo {p q : R} (h : IsCoprime p q) (x y : R) :
    ∃ z : R, p ∣ z - x ∧ q ∣ z - y := by
  obtain ⟨s, t, he⟩ := h
  refine ⟨x + s * p * (y - x), ⟨s * (y - x), by ring⟩, ⟨t * (x - y), ?_⟩⟩
  linear_combination (y - x) * he

theorem mulDvd {p q z : R} (h : IsCoprime p q) (hp : p ∣ z) (hq : q ∣ z) :
    p * q ∣ z := by
  obtain ⟨s, t, he⟩ := h
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  refine ⟨s * v + t * u, ?_⟩
  calc
    z = (s * p + t * q) * z := by rw [he, one_mul]
    _ = s * p * z + t * q * z := by ring
    _ = s * p * (q * v) + t * q * (p * u) := by rw [← hv, ← hu]
    _ = p * q * (s * v + t * u) := by ring

theorem prodBez (f : ι → R) (r : R) (S : Finset ι) :
    (∀ i ∈ S, IsCoprime (f i) r) → IsCoprime (∏ i ∈ S, f i) r := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro _
      rw [Finset.prod_empty]
      exact ⟨1, 0, by ring⟩
  | @insert i S hi ih =>
      intro h
      rw [Finset.prod_insert hi]
      exact mulBez (h i (Finset.mem_insert_self i S))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem oldBez (f : ι → R)
    (pw : ∀ i j, i ≠ j → IsCoprime (f i) (f j))
    (S : Finset ι) {i : ι} (hi : i ∉ S) :
    IsCoprime (∏ j ∈ S, f j) (f i) :=
  prodBez f (f i) S (fun j hj => pw j i (fun e => hi (e ▸ hj)))

private theorem productDivides (f : ι → R)
    (pw : ∀ i j, i ≠ j → IsCoprime (f i) (f j))
    (S : Finset ι) (z : R) :
    (∀ i ∈ S, f i ∣ z) → (∏ i ∈ S, f i) ∣ z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      intro h
      rw [Finset.prod_insert hi]
      exact mulDvd (swapBez (oldBez f pw S hi))
        (h i (Finset.mem_insert_self i S))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem prodDvdIff (f : ι → R)
    (pw : ∀ i j, i ≠ j → IsCoprime (f i) (f j))
    (S : Finset ι) (z : R) :
    (∏ i ∈ S, f i) ∣ z ↔ ∀ i ∈ S, f i ∣ z := by
  constructor
  · intro h i hi
    exact dvd_trans (Finset.dvd_prod_of_mem f hi) h
  · exact productDivides f pw S z

theorem solveFinite (f : ι → R)
    (pw : ∀ i j, i ≠ j → IsCoprime (f i) (f j))
    (S : Finset ι) (v : ι → R) :
    ∃ z : R, ∀ i ∈ S, f i ∣ z - v i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i S hi ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨z, hz, hy⟩ := glueTwo (oldBez f pw S hi) g (v i)
      refine ⟨z, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with e | h
      · subst j
        exact hy
      · have hd : f j ∣ z - g := dvd_trans (Finset.dvd_prod_of_mem f h) hz
        rw [show z - v j = (z - g) + (g - v j) by ring]
        exact dvd_add hd (hg j h)

end Bezout

section Polynomials

variable {K ι : Type*} [Field K]

abbrev block (a : K) (n : ℕ) : K[X] := (X - C a) ^ n

abbrev nodeIdeal (a : K) (n : ℕ) : Ideal K[X] :=
  Ideal.span ({block a n} : Set K[X])

abbrev Jet (a : K) (n : ℕ) := K[X] ⧸ nodeIdeal a n

theorem linearBez {a b : K} (hab : a ≠ b) :
    IsCoprime ((X : K[X]) - C a) (X - C b) := by
  have hn : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨C ((b - a)⁻¹), -C ((b - a)⁻¹), ?_⟩
  calc
    _ = C ((b - a)⁻¹) * (C b - C a) := by ring
    _ = C ((b - a)⁻¹ * (b - a)) := by rw [map_mul, map_sub]
    _ = 1 := by rw [inv_mul_cancel₀ hn, map_one]

theorem nodeBez {a : ι → K} (ha : Function.Injective a) (m : ι → ℕ)
    (i j : ι) (hij : i ≠ j) : IsCoprime (block (a i) (m i)) (block (a j) (m j)) :=
  powersBez (linearBez (fun e => hij (ha e))) (m i) (m j)

/-- Horner expansion in the local parameter, lowest digit first. -/
def digits (a : K) : (n : ℕ) → (Fin n → K) →ₗ[K] K[X]
  | 0 => 0
  | n + 1 => {
      toFun := fun c =>
        C (c 0) + (X - C a) * digits a n (fun j => c j.succ)
      map_add' := by
        intro c d
        change C (c 0 + d 0) + (X - C a) *
          digits a n ((fun j : Fin n => c j.succ) + (fun j : Fin n => d j.succ)) =
          (C (c 0) + (X - C a) * digits a n (fun j => c j.succ)) +
          (C (d 0) + (X - C a) * digits a n (fun j => d j.succ))
        rw [map_add, map_add]
        ring
      map_smul' := by
        intro k c
        change C (k * c 0) + (X - C a) *
          digits a n (k • (fun j : Fin n => c j.succ)) =
          k • (C (c 0) + (X - C a) * digits a n (fun j => c j.succ))
        simp only [map_mul, map_smul, Algebra.smul_def]
        change C k * C (c 0) + (X - C a) *
          (C k * digits a n (fun j => c j.succ)) =
          C k * (C (c 0) + (X - C a) * digits a n (fun j => c j.succ))
        ring
    }

theorem digits_succ (a : K) (n : ℕ) (c : Fin (n + 1) → K) :
    digits a (n + 1) c = C (c 0) + (X - C a) * digits a n (fun j => c j.succ) :=
  rfl

private theorem peel (a : K) (p : K[X]) : X - C a ∣ p - C (p.eval a) := by
  apply Polynomial.dvd_iff_isRoot.mpr
  simp [Polynomial.IsRoot]

theorem existsDigits (a : K) (n : ℕ) :
    ∀ p : K[X], ∃ c : Fin n → K, (X - C a) ^ n ∣ p - digits a n c := by
  induction n with
  | zero =>
      intro p
      exact ⟨0, by simp⟩
  | succ n ih =>
      intro p
      obtain ⟨q, hq⟩ := peel a p
      obtain ⟨c, t, ht⟩ := ih q
      refine ⟨Fin.cons (p.eval a) c, t, ?_⟩
      simp only [digits_succ, Fin.cons_zero, Fin.cons_succ, pow_succ]
      linear_combination hq + (X - C a) * ht

theorem digitsZero (a : K) (n : ℕ) :
    ∀ c : Fin n → K, (X - C a) ^ n ∣ digits a n c → c = 0 := by
  induction n with
  | zero =>
      intro c _
      exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
      intro c h
      obtain ⟨t, ht⟩ := h
      rw [digits_succ, pow_succ] at ht
      have h0 : c 0 = 0 := by
        have e := congrArg (Polynomial.eval a) ht
        simpa using e
      have hn : (X : K[X]) - C a ≠ 0 := by
        intro he
        have e := congrArg (fun p : K[X] => p.coeff 1) he
        simpa using e
      have he : (X - C a) * digits a n (fun j => c j.succ) =
          (X - C a) * ((X - C a) ^ n * t) := by
        simpa only [h0, map_zero, zero_add, mul_assoc, mul_left_comm, mul_comm] using ht
      have htail : (fun j : Fin n => c j.succ) = 0 :=
        ih _ ⟨t, mul_left_cancel₀ hn he⟩
      exact funext (fun i => Fin.cases (motive := fun j => c j = 0)
        h0 (fun j => congrFun htail j) i)

def digitMap (a : K) (n : ℕ) : (Fin n → K) →ₗ[K] Jet a n :=
  (Ideal.Quotient.mkₐ K (nodeIdeal a n)).toLinearMap.comp (digits a n)

theorem digitMap_bijective (a : K) (n : ℕ) : Function.Bijective (digitMap a n) := by
  constructor
  · intro u v h
    have hz : digitMap a n (u - v) = 0 := by rw [map_sub, h, sub_self]
    change Ideal.Quotient.mk (nodeIdeal a n) (digits a n (u - v)) = 0 at hz
    exact sub_eq_zero.mp (digitsZero a n _
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)))
  · intro w
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨c, hc⟩ := existsDigits a n p
    refine ⟨c, ?_⟩
    symm
    change Ideal.Quotient.mk (nodeIdeal a n) p =
      Ideal.Quotient.mk (nodeIdeal a n) (digits a n c)
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hc)

def joint (a : ι → K) (m : ι → ℕ) : K[X] →ₐ[K] ((i : ι) → Jet (a i) (m i)) where
  toFun p i := (Ideal.Quotient.mkₐ K (nodeIdeal (a i) (m i))) p
  map_zero' := funext fun i => (Ideal.Quotient.mkₐ K (nodeIdeal (a i) (m i))).map_zero
  map_one' := funext fun i => (Ideal.Quotient.mkₐ K (nodeIdeal (a i) (m i))).map_one
  map_add' p q := funext fun i => (Ideal.Quotient.mkₐ K (nodeIdeal (a i) (m i))).map_add p q
  map_mul' p q := funext fun i => (Ideal.Quotient.mkₐ K (nodeIdeal (a i) (m i))).map_mul p q
  commutes' k := funext fun i => (Ideal.Quotient.mkₐ K (nodeIdeal (a i) (m i))).commutes k

variable [Fintype ι]

def total (a : ι → K) (m : ι → ℕ) : K[X] := ∏ i, block (a i) (m i)

theorem total_dvd_iff (a : ι → K) (m : ι → ℕ) (ha : Function.Injective a) (p : K[X]) :
    total a m ∣ p ↔ ∀ i, block (a i) (m i) ∣ p := by
  simpa [total] using
    (prodDvdIff (fun i => block (a i) (m i)) (nodeBez ha m) Finset.univ p)

theorem liftReps (a : ι → K) (m : ι → ℕ) (ha : Function.Injective a) (v : ι → K[X]) :
    ∃ p : K[X], ∀ i, block (a i) (m i) ∣ p - v i := by
  obtain ⟨p, hp⟩ :=
    solveFinite (fun i => block (a i) (m i)) (nodeBez ha m) Finset.univ v
  exact ⟨p, fun i => hp i (Finset.mem_univ i)⟩

theorem hermite (a : ι → K) (m : ι → ℕ) (ha : Function.Injective a)
    (c : (i : ι) → Fin (m i) → K) :
    ∃ p : K[X],
      (∀ i, block (a i) (m i) ∣ p - digits (a i) (m i) (c i)) ∧
      ∀ q : K[X],
        (∀ i, block (a i) (m i) ∣ q - digits (a i) (m i) (c i)) ↔
          total a m ∣ q - p := by
  let v : ι → K[X] := fun i => digits (a i) (m i) (c i)
  obtain ⟨p, hp⟩ := liftReps a m ha v
  refine ⟨p, hp, ?_⟩
  intro q
  change (∀ i, block (a i) (m i) ∣ q - v i) ↔ total a m ∣ q - p
  rw [total_dvd_iff a m ha]
  constructor
  · intro h i
    rw [show q - p = (q - v i) - (p - v i) by ring]
    exact dvd_sub (h i) (hp i)
  · intro h i
    rw [show q - v i = (q - p) + (p - v i) by ring]
    exact dvd_add (h i) (hp i)

theorem ker_joint (a : ι → K) (m : ι → ℕ) (ha : Function.Injective a) :
    RingHom.ker (joint a m) = Ideal.span ({total a m} : Set K[X]) := by
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, total_dvd_iff a m ha]
  constructor
  · intro h i
    have he : Ideal.Quotient.mk (nodeIdeal (a i) (m i)) p = 0 := congrFun h i
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  · intro h
    apply funext
    intro i
    change Ideal.Quotient.mk (nodeIdeal (a i) (m i)) p = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (h i))

theorem joint_surjective (a : ι → K) (m : ι → ℕ) (ha : Function.Injective a) :
    Function.Surjective (joint a m) := by
  classical
  intro w
  choose v hv using (fun i : ι => Ideal.Quotient.mk_surjective (w i))
  obtain ⟨p, hp⟩ := liftReps a m ha v
  refine ⟨p, funext fun i => ?_⟩
  change Ideal.Quotient.mk (nodeIdeal (a i) (m i)) p = w i
  rw [← hv i, Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton.mpr (hp i)

def jetEquiv (a : ι → K) (m : ι → ℕ) (ha : Function.Injective a) :
    (K[X] ⧸ Ideal.span ({total a m} : Set K[X])) ≃ₐ[K] ((i : ι) → Jet (a i) (m i)) := by
  rw [← ker_joint a m ha]
  let r : ((i : ι) → Jet (a i) (m i)) → K[X] :=
    fun w => Classical.choose (joint_surjective a m ha w)
  have hr : Function.RightInverse r (joint a m) :=
    fun w => Classical.choose_spec (joint_surjective a m ha w)
  exact Ideal.quotientKerAlgEquivOfRightInverse hr

/-- Flatten the independent local coordinates to one function space. -/
def tupleMap (a : ι → K) (m : ι → ℕ) :
    ((Σ i, Fin (m i)) → K) →ₗ[K] ((i : ι) → Jet (a i) (m i)) where
  toFun c i := digitMap (a i) (m i) (fun j => c ⟨i, j⟩)
  map_add' c d := funext fun i => (digitMap (a i) (m i)).map_add
    (fun j => c ⟨i, j⟩) (fun j => d ⟨i, j⟩)
  map_smul' k c := funext fun i => (digitMap (a i) (m i)).map_smul k
    (fun j => c ⟨i, j⟩)

theorem tupleMap_bijective (a : ι → K) (m : ι → ℕ) :
    Function.Bijective (tupleMap a m) := by
  classical
  constructor
  · intro c d h
    funext z
    obtain ⟨i, j⟩ := z
    have hi : digitMap (a i) (m i) (fun k => c ⟨i, k⟩) =
        digitMap (a i) (m i) (fun k => d ⟨i, k⟩) := congrFun h i
    exact congrFun ((digitMap_bijective (a i) (m i)).1 hi) j
  · intro w
    choose c hc using (fun i : ι => (digitMap_bijective (a i) (m i)).2 (w i))
    exact ⟨fun z => c z.1 z.2, funext hc⟩

theorem jet_finrank (a : ι → K) (m : ι → ℕ) (ha : Function.Injective a) :
    Module.finrank K (K[X] ⧸ Ideal.span ({total a m} : Set K[X])) = ∑ i, m i := by
  classical
  let e := LinearEquiv.ofBijective (tupleMap a m) (tupleMap_bijective a m)
  calc
    _ = Module.finrank K ((i : ι) → Jet (a i) (m i)) :=
      (jetEquiv a m ha).toLinearEquiv.finrank_eq
    _ = Module.finrank K ((Σ i, Fin (m i)) → K) := e.finrank_eq.symm
    _ = ∑ i, m i := by simp [Module.finrank_pi, Fintype.card_sigma]

end Polynomials

section RationalChecks

private abbrev xq : ℚ[X] := X

private def cubicA : ℚ[X] := 1 + 2 * xq + 3 * xq^2 - 3 * xq^3

example :
    xq^2 ∣ cubicA - (1 + 2 * xq) ∧
    (xq - 1)^2 ∣ cubicA - (3 - (xq - 1)) := by
  constructor
  · exact ⟨3 - 3 * xq, by unfold cubicA; ring⟩
  · exact ⟨-3 * (xq + 1), by unfold cubicA; ring⟩

private abbrev halfC : ℚ[X] := C (1 / 2 : ℚ)
private def cubicB : ℚ[X] := 1 + halfC * xq - halfC * xq^2 + xq^3

example :
    xq^3 ∣ cubicB - (1 + halfC * xq - halfC * xq^2) ∧
    xq - 1 ∣ cubicB - 2 := by
  constructor
  · exact ⟨1, by unfold cubicB; ring⟩
  · exact ⟨xq^2 + (1 - halfC) * xq + 1, by unfold cubicB; ring⟩

end RationalChecks

end

end TauCeti.PolynomialJets
