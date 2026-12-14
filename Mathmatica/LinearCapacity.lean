import Mathmatica.BoundaryCapacity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Exact zero-error deterministic communication for the graph of a linear map.
Local computation is uncharged. The output party holds the proposed image. -/
namespace LinearCapacity
open BoundaryCapacity
open scoped Classical
noncomputable section
abbrev V (n : ℕ) := Fin n → ZMod 2
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) (ZMod 2)
variable {m n p : ℕ} (A : Mat m n)

theorem image_size : Nat.card A.mulVecLin.range = 2 ^ A.rank := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card,
    Matrix.finrank_range_mulVecLin]

/-- Select one input for each attainable output. -/
def rep (z : A.mulVecLin.range) : V n := z.property.choose

theorem rep_spec (z : A.mulVecLin.range) : A.mulVecLin (rep A z) = z.val :=
  z.property.choose_spec

private theorem count {K : ℕ} (f : A.mulVecLin.range → Fin K)
    (inj : Function.Injective f) : 2^A.rank ≤ K := by
  rw [← image_size A]
  simpa using Nat.card_le_card_of_injective f inj

def code : A.mulVecLin.range ≃ Fin (2^A.rank) := by
  letI := Fintype.ofFinite A.mulVecLin.range
  exact Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, image_size])

/-- No linearity is required of either the encoder or the test. -/
def Summary (K : ℕ) : Prop :=
  ∃ E : V n → Fin K, ∃ D : Fin K → V m → Prop,
    ∀ x y, D (E x) y ↔ A.mulVecLin x = y

theorem summary_iff (K : ℕ) : Summary A K ↔ 2^A.rank ≤ K := by
  constructor
  · rintro ⟨E,D,h⟩
    apply count A (fun z => E (rep A z))
    intro z w e
    change E (rep A z) = E (rep A w) at e
    apply Subtype.ext
    rw [← rep_spec A z, ← h, e, h, rep_spec]
  · intro le
    let E (x : V n) := Fin.castLE le (code A (A.mulVecLin.rangeRestrict x))
    refine ⟨E, fun a y => ∃ x, E x = a ∧ A.mulVecLin x = y, ?_⟩
    intro x y
    constructor
    · rintro ⟨u,e,rfl⟩
      have eq := (code A).injective (a₁ := A.mulVecLin.rangeRestrict u)
        (a₂ := A.mulVecLin.rangeRestrict x) (Fin.ext (congrArg (fun a : Fin K => a.val) e))
      exact (congrArg Subtype.val eq).symm
    · exact fun h => ⟨x,rfl,h⟩

theorem bits (k : ℕ) : Summary A (2^k) ↔ A.rank ≤ k := by
  rw [summary_iff, Nat.pow_le_pow_iff_right (by decide : 1 < 2)]

/-- Information destroyed by the next layer, restricted to the reachable subspace. -/
def loss (B : Mat p m) :=
  Module.finrank (ZMod 2) (B.mulVecLin.domRestrict A.mulVecLin.range).ker

theorem balance (B : Mat p m) : (B * A).rank + loss A B = A.rank := by
  have h := (B.mulVecLin.domRestrict A.mulVecLin.range).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h
  unfold loss
  simp only [← Matrix.finrank_range_mulVecLin]
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact h

theorem invariant (U : Mat m m) (W : Mat n n) (hu : U.det ≠ 0) (hw : W.det ≠ 0) :
    (U * A * W).rank = A.rank := by
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero W _ hw,
      Matrix.rank_mul_eq_right_of_det_ne_zero U _ hu]

theorem parallel {u v : ℕ} (B : Mat u v) :
    Module.finrank (ZMod 2) (A.mulVecLin.prodMap B.mulVecLin).range = A.rank + B.rank := by
  rw [LinearMap.range_prodMap, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod,
    Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]

/-- The parties may freely recode their own inputs. The protocol itself may
alternate speakers and use all earlier packets to choose the next speaker. -/
def Feasible (b t : ℕ) : Prop :=
  ∃ L : V n → ℕ, ∃ R : V m → ℕ, ∃ P : Protocol (2^b) Bool t,
    ∀ x y, P.run (L x) (R y) = true ↔ A.mulVecLin x = y

theorem communication (b t : ℕ) : Feasible A b t ↔ A.rank ≤ b*t := by
  constructor
  · rintro ⟨L,R,P,ok⟩
    rw [← Nat.pow_le_pow_iff_right (by decide : 1 < 2), Nat.pow_mul]
    apply count A (fun z => ⟨P.trace (L (rep A z)) (R z.val), P.bounded _ _⟩)
    intro z w eq
    have h := congrArg (fun i : Fin ((2^b)^t) => i.val) eq
    apply Subtype.ext
    rw [← rep_spec A z, ← ok, P.rectangle _ _ _ _ h, ok, rep_spec]
  · intro le
    obtain ⟨E,D,h⟩ := (bits A (b*t)).mpr le
    let R (y : V m) := (Fintype.equivFin (V m) y).val
    have inj : Function.Injective R :=
      fun _ _ e => (Fintype.equivFin (V m)).injective (Fin.ext e)
    let test (a r : ℕ) : Bool := decide (∃ i : Fin (2^(b*t)), i.val = a ∧
      D i (Function.invFun R r))
    obtain ⟨P,ok⟩ := Protocol.transmit (2^b) t (Nat.two_pow_pos _) id test
    refine ⟨fun x => (E x).val, R, P, fun x y => ?_⟩
    have bound : id (E x).val < (2^b)^t := by rw [← Nat.pow_mul]; exact (E x).isLt
    rw [ok _ _ bound]
    simp only [test, id, decide_eq_true_eq, Function.leftInverse_invFun inj y]
    constructor
    · rintro ⟨i,ei,di⟩
      exact (h x y).mp ((Fin.ext ei : i = E x) ▸ di)
    · exact fun e => ⟨E x,rfl,(h x y).mpr e⟩

theorem preserve_iff (B : Mat p m) :
    (B * A).rank = A.rank ↔
      (B.mulVecLin.domRestrict A.mulVecLin.range).ker = ⊥ := by
  rw [← Submodule.finrank_eq_zero]
  change _ ↔ loss A B = 0
  have := balance A B
  omega

theorem collapse_iff (B : Mat p m) :
    (B * A).rank = 0 ↔ A.mulVecLin.range ≤ B.mulVecLin.ker := by
  rw [← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_mul, LinearMap.range_comp,
    Submodule.finrank_eq_zero, eq_bot_iff, Submodule.map_le_iff_le_comap]
  rfl

/-- Interfacial coordinates cancel when adjacent layers agree on the coding. -/
theorem internal_basis (B : Mat p m) (U W : Mat m m) (cancel : W * U = 1) :
    (B * W) * (U * A) = B * A := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc W, cancel, Matrix.one_mul]

def flow (layers : ℕ → Mat m m) : ℕ → Mat m n
  | 0 => A
  | i+1 => layers i * flow layers i

theorem budget (layers : ℕ → Mat m m) (k : ℕ) :
    (flow A layers k).rank +
      ∑ i ∈ Finset.range k, loss (flow A layers i) (layers i) = A.rank := by
  induction k with
  | zero => simp [flow]
  | succ k ih =>
    rw [Finset.sum_range_succ, flow]
    have := balance (flow A layers k) (layers k)
    omega

theorem no_revival (layers : ℕ → Mat m m) {i j : ℕ} (h : i ≤ j) :
    (flow A layers j).rank ≤ (flow A layers i).rank := by
  induction h with
  | refl => exact le_rfl
  | step h ih =>
    rw [flow]
    exact le_trans (Matrix.rank_mul_le_right _ _) ih

/-- Product over an arbitrary window. The width may differ at every index. -/
def segment (w : ℕ → ℕ) (F : ∀ i, Mat (w (i+1)) (w i)) (i : ℕ) :
    (k : ℕ) → Mat (w (i+k)) (w i)
  | 0 => 1
  | k+1 => F (i+k) * segment w F i k

section Windows
variable (w : ℕ → ℕ) (F : ∀ i, Mat (w (i+1)) (w i))
  (U W : ∀ i, Mat (w i) (w i))

theorem conjugate (cancel : ∀ i, W i * U i = 1) (back : ∀ i, U i * W i = 1)
    (i k : ℕ) :
    segment w (fun j => U (j+1) * F j * W j) i k =
      U (i+k) * segment w F i k * W i := by
  induction k with
  | zero => simp [segment, back]
  | succ k ih =>
    rw [segment, ih, segment]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (W (i+k)) (U (i+k)), cancel,
      Matrix.one_mul]
    rfl

theorem profile (cancel : ∀ i, W i * U i = 1) (back : ∀ i, U i * W i = 1)
    (hu : ∀ i, (U i).det ≠ 0) (hw : ∀ i, (W i).det ≠ 0) (i k : ℕ) :
    (segment w (fun j => U (j+1) * F j * W j) i k).rank =
      (segment w F i k).rank := by
  rw [conjugate w F U W cancel back, invariant _ _ _ (hu _) (hw _)]

theorem window_budget (i k : ℕ) :
    (segment w F i k).rank +
      ∑ j ∈ Finset.range k, loss (segment w F i j) (F (i+j)) = w i := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    rw [Finset.sum_range_succ, segment]
    have h := balance (segment w F i k) (F (i+k))
    omega
end Windows

/-- A k-dimensional linear intermediate representation must pay for every
independent output direction, even with unrestricted local basis choices. -/
theorem bottleneck (B : Mat m p) (C : Mat p n) (h : B * C = A) : A.rank ≤ p := by
  rw [← h]
  exact le_trans (Matrix.rank_mul_le_left B C) (Matrix.rank_le_width B)

/-- Linear summaries attain the optimum even among nonlinear encoders. -/
theorem factor : ∃ B : Mat m A.rank, ∃ C : Mat A.rank n, B * C = A := by
  let e := LinearEquiv.ofFinrankEq (R := ZMod 2) A.mulVecLin.range (V A.rank)
    (by rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin])
  let down := e.toLinearMap.comp A.mulVecLin.rangeRestrict
  let up := A.mulVecLin.range.subtype.comp e.symm.toLinearMap
  refine ⟨LinearMap.toMatrix' up, LinearMap.toMatrix' down, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_apply']
  ext x
  simp [up, down]

/-- If preprocessing supplies E x, the residual problem still needs enough
packets to cover every dimension not paid for by that side information. -/
theorem side_information (E C : Mat m n) (split : A = E + C)
    (b t : ℕ) (ok : Feasible C b t) : A.rank ≤ E.rank + b*t := by
  have h := (communication C b t).mp ok
  rw [split, ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_add]
  apply le_trans (Submodule.finrank_mono (LinearMap.range_add_le _ _))
  have e := Submodule.finrank_sup_add_finrank_inf_eq E.mulVecLin.range C.mulVecLin.range
  simp only [← Matrix.finrank_range_mulVecLin] at *
  omega

/-- Same single-layer ranks, different two-layer capacities. -/
theorem alignment :
    ∃ P Q : Mat 2 2, P.rank = 1 ∧ Q.rank = 1 ∧ (P * P).rank = 1 ∧ (Q * P).rank = 0 := by
  let a : Fin 2 → ZMod 2 := fun i => if i = 0 then 1 else 0
  let b : Fin 2 → ZMod 2 := fun i => if i = 1 then 1 else 0
  refine ⟨Matrix.diagonal a, Matrix.diagonal b, ?_⟩
  simp only [Matrix.diagonal_mul_diagonal, Matrix.rank_diagonal]
  decide +revert

/-- The right party is given E x for free, in addition to its proposal y. -/
def Assisted (E : Mat p n) (b t : ℕ) : Prop :=
  ∃ L : V n → ℕ, ∃ R : V p × V m → ℕ, ∃ P : Protocol (2^b) Bool t,
    ∀ x y, P.run (L x) (R (E.mulVecLin x, y)) = true ↔ A.mulVecLin x = y

/-- Restrict to the zero fiber for the lower bound. On each other fiber,
subtract a shared representative and send only its residual image. -/
theorem assisted_iff (E : Mat p n) (b t : ℕ) :
    Assisted A E b t ↔
      Module.finrank (ZMod 2) (A.mulVecLin.domRestrict E.mulVecLin.ker).range ≤ b*t := by
  let f := A.mulVecLin.domRestrict E.mulVecLin.ker
  let _ := Fintype.ofFinite f.range
  have card : Fintype.card f.range = 2 ^ Module.finrank (ZMod 2) f.range := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  change _ ↔ Module.finrank (ZMod 2) f.range ≤ b*t
  rw [← Nat.pow_le_pow_iff_right (by decide : 1 < 2), ← card, Nat.pow_mul]
  constructor
  · rintro ⟨L,R,P,ok⟩
    let x (z : f.range) : E.mulVecLin.ker := z.property.choose
    have hz (z : f.range) : A.mulVecLin (x z).val = z.val := z.property.choose_spec
    have right (z : f.range) (y : V m) :
        P.run (L (x z).val) (R (0,y)) = true ↔ z.val = y := by
      have h := ok (x z).val y
      rw [hz, show E.mulVecLin (x z).val = 0 from (x z).property] at h
      exact h
    let tr (z : f.range) : Fin ((2^b)^t) :=
      ⟨P.trace (L (x z).val) (R (0,z.val)), P.bounded _ _⟩
    have inj : Function.Injective tr := by
      intro z w eq
      have h := congrArg (fun i : Fin ((2^b)^t) => i.val) eq
      apply Subtype.ext
      rw [← right z w.val, P.rectangle _ _ _ _ h, right]
    simpa using Fintype.card_le_of_injective tr inj
  · intro le
    let pick (u : V p) : V n := Function.invFun E.mulVecLin u
    have good (x : V n) : E.mulVecLin (pick (E.mulVecLin x)) = E.mulVecLin x :=
      Function.invFun_eq ⟨x,rfl⟩
    let delta (x : V n) : E.mulVecLin.ker :=
      ⟨x - pick (E.mulVecLin x), by rw [LinearMap.mem_ker, map_sub, good, sub_self]⟩
    let z (x : V n) := f.rangeRestrict (delta x)
    let L (x : V n) := (Fintype.equivFin f.range (z x)).val
    let R (uy : V p × V m) := (Fintype.equivFin (V p × V m) uy).val
    have inj : Function.Injective R :=
      fun _ _ e => (Fintype.equivFin _).injective (Fin.ext e)
    let test (a r : ℕ) : Bool := decide (∃ v : f.range,
      (Fintype.equivFin f.range v).val = a ∧
      v.val + A.mulVecLin (pick (Function.invFun R r).1) = (Function.invFun R r).2)
    obtain ⟨P,ok⟩ := Protocol.transmit (2^b) t (Nat.two_pow_pos _) id test
    refine ⟨L,R,P,fun x y => ?_⟩
    have bound : id (L x) < (2^b)^t :=
      lt_of_lt_of_le (Fintype.equivFin f.range (z x)).isLt le
    rw [ok _ _ bound]
    simp only [test, id, decide_eq_true_eq, Function.leftInverse_invFun inj _]
    have rebuild : (z x).val + A.mulVecLin (pick (E.mulVecLin x)) = A.mulVecLin x := by
      change A.mulVecLin (x - pick (E.mulVecLin x)) + _ = _
      rw [map_sub, sub_add_cancel]
    constructor
    · rintro ⟨v,e,h⟩
      have hv : v = z x := (Fintype.equivFin _).injective (Fin.ext e)
      rw [hv, rebuild] at h
      exact h
    · exact fun h => ⟨z x,rfl,rebuild.trans h⟩

/-- The joint rank counts already supplied information plus new information. -/
theorem joint (E : Mat p n) :
    E.rank + Module.finrank (ZMod 2) (A.mulVecLin.domRestrict E.mulVecLin.ker).range =
      Module.finrank (ZMod 2) (E.mulVecLin.prod A.mulVecLin).range := by
  have h := (A.mulVecLin.domRestrict E.mulVecLin.ker).finrank_range_add_finrank_ker
  have k := (E.mulVecLin.prod A.mulVecLin).finrank_range_add_finrank_ker
  have e := E.mulVecLin.finrank_range_add_finrank_ker
  have iso := (Submodule.comapSubtypeEquivOfLe
    (show E.mulVecLin.ker ⊓ A.mulVecLin.ker ≤ E.mulVecLin.ker from inf_le_left)).finrank_eq
  rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq] at iso
  rw [LinearMap.ker_domRestrict, iso] at h
  rw [LinearMap.ker_prod] at k
  rw [← Matrix.finrank_range_mulVecLin]
  omega

theorem charged (E : Mat p n) (b t : ℕ) (ok : Assisted A E b t) :
    A.rank ≤ E.rank + b*t := by
  have h := (assisted_iff A E b t).mp ok
  have k := (E.mulVecLin.prod A.mulVecLin).finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod] at k
  have le := Submodule.finrank_mono
    (show E.mulVecLin.ker ⊓ A.mulVecLin.ker ≤ A.mulVecLin.ker from inf_le_right)
  have a := A.mulVecLin.finrank_range_add_finrank_ker
  have j := joint A E
  simp only [← Matrix.finrank_range_mulVecLin] at *
  omega

end
end LinearCapacity
