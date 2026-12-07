import Mathlib.Tactic

namespace IndependentRealCircleBridge

def sqdist (a b : ℝ × ℝ) : ℝ := (a.1-b.1)^2+(a.2-b.2)^2

def cross (a b c : ℝ × ℝ) : ℝ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

noncomputable def center (a b c : ℝ × ℝ) : ℝ × ℝ :=
  let u := (b.1-a.1,b.2-a.2)
  let v := (c.1-a.1,c.2-a.2)
  (a.1 + ((u.1^2+u.2^2)*v.2-(v.1^2+v.2^2)*u.2)/(2*cross a b c),
   a.2 + ((v.1^2+v.2^2)*u.1-(u.1^2+u.2^2)*v.1)/(2*cross a b c))

theorem center_equal_a_b (a b c : ℝ × ℝ) (h : cross a b c ≠ 0) :
    sqdist (center a b c) a = sqdist (center a b c) b := by
  rcases a with ⟨ax,ay⟩
  rcases b with ⟨bx,by_⟩
  rcases c with ⟨cx,cy⟩
  dsimp [sqdist,center,cross] at h ⊢
  field_simp [h]
  <;> ring

theorem center_equal_a_c (a b c : ℝ × ℝ) (h : cross a b c ≠ 0) :
    sqdist (center a b c) a = sqdist (center a b c) c := by
  rcases a with ⟨ax,ay⟩
  rcases b with ⟨bx,by_⟩
  rcases c with ⟨cx,cy⟩
  dsimp [sqdist,center,cross] at h ⊢
  field_simp [h]
  <;> ring

theorem center_radiusSq_formula (a b c : ℝ × ℝ) (h : cross a b c ≠ 0) :
    sqdist (center a b c) a =
      sqdist a b * sqdist b c * sqdist c a / (4 * (cross a b c)^2) := by
  rcases a with ⟨ax,ay⟩
  rcases b with ⟨bx,by_⟩
  rcases c with ⟨cx,cy⟩
  dsimp [sqdist,center,cross] at h ⊢
  field_simp [h]
  <;> ring

theorem center_unique (a b c o : ℝ × ℝ) (h : cross a b c ≠ 0)
    (hab : sqdist o a = sqdist o b) (hac : sqdist o a = sqdist o c) :
    o = center a b c := by
  rcases a with ⟨ax,ay⟩
  rcases b with ⟨bx,by_⟩
  rcases c with ⟨cx,cy⟩
  rcases o with ⟨ox,oy⟩
  dsimp [sqdist] at hab hac
  dsimp [cross] at h
  have h2 : (2:ℝ) * ((bx-ax)*(cy-ay)-(by_-ay)*(cx-ax)) ≠ 0 :=
    mul_ne_zero (by norm_num) h
  have hx : ox-ax =
      (((bx-ax)^2+(by_-ay)^2)*(cy-ay)-((cx-ax)^2+(cy-ay)^2)*(by_-ay)) /
        (2*((bx-ax)*(cy-ay)-(by_-ay)*(cx-ax))) := by
    apply (eq_div_iff h2).2
    linear_combination (cy-ay)*hab - (by_-ay)*hac
  have hy : oy-ay =
      (((cx-ax)^2+(cy-ay)^2)*(bx-ax)-((bx-ax)^2+(by_-ay)^2)*(cx-ax)) /
        (2*((bx-ax)*(cy-ay)-(by_-ay)*(cx-ax))) := by
    apply (eq_div_iff h2).2
    linear_combination (bx-ax)*hac - (cx-ax)*hab
  apply Prod.ext
  · dsimp [center,cross]
    linarith [hx]
  · dsimp [center,cross]
    linarith [hy]

#print axioms center_equal_a_b
#print axioms center_equal_a_c
#print axioms center_radiusSq_formula
#print axioms center_unique
end IndependentRealCircleBridge
