import Mathlib.Tactic

namespace IndependentRadiusAudit

def A : ℚ × ℚ := (-2, 0)
def B : ℚ × ℚ := (2, 0)
def C : ℚ × ℚ := (0, 4)
def D : ℚ × ℚ := (2, -3)
def E : ℚ × ℚ := (4, 5)
def cross (a b c : ℚ × ℚ) : ℚ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def sqdist (a b : ℚ × ℚ) : ℚ := (a.1-b.1)^2+(a.2-b.2)^2
def radiusSq (a b c : ℚ × ℚ) : ℚ :=
  sqdist a b * sqdist b c * sqdist c a / (4 * (cross a b c)^2)
def normSq (a : ℚ × ℚ) : ℚ := a.1^2+a.2^2
def circleDet (a b c d : ℚ × ℚ) : ℚ :=
  let x := a.1-d.1; let y := a.2-d.2; let z := normSq a-normSq d
  let u := b.1-d.1; let v := b.2-d.2; let w := normSq b-normSq d
  let r := c.1-d.1; let s := c.2-d.2; let t := normSq c-normSq d
  x*(v*t-w*s)-y*(u*t-w*r)+z*(u*s-v*r)

theorem all_triples_noncollinear :
    cross A B C ≠ 0 ∧ cross A B D ≠ 0 ∧ cross A B E ≠ 0 ∧
    cross A C D ≠ 0 ∧ cross A C E ≠ 0 ∧ cross A D E ≠ 0 ∧
    cross B C D ≠ 0 ∧ cross B C E ≠ 0 ∧ cross B D E ≠ 0 ∧ cross C D E ≠ 0 := by
  norm_num [cross,A,B,C,D,E]

theorem all_quadruple_circle_determinants_nonzero :
    circleDet A B C D ≠ 0 ∧ circleDet A B C E ≠ 0 ∧ circleDet A B D E ≠ 0 ∧
    circleDet A C D E ≠ 0 ∧ circleDet B C D E ≠ 0 := by
  norm_num [circleDet,normSq,A,B,C,D,E]

theorem exact_radius_table :
    [radiusSq A B C, radiusSq A B D, radiusSq A B E,
     radiusSq A C D, radiusSq A C E, radiusSq A D E,
     radiusSq B C D, radiusSq B C E, radiusSq B D E, radiusSq C D E] =
    [25/4, 25/4, 1769/100, 6625/484, 5185/196, 25925/1444,
     265/4, 2465/324, 493/4, 15317/900] := by
  norm_num [radiusSq,sqdist,cross,A,B,C,D,E]

theorem only_one_repeated_radius_value :
    ([25/4, 1769/100, 6625/484, 5185/196, 25925/1444,
      265/4, 2465/324, 493/4, 15317/900] : List ℚ).Pairwise (· ≠ ·) := by
  norm_num [List.pairwise_cons]

-- Pure counting consequence for a63-vertex triple-coloring proof:
-- H ≤ A+57 B, A≤3633556, B≤58590 implies fewer bad5sets than all5sets.
theorem strict_63_count (H a b : ℕ) (ha : a ≤ 3633556) (hb : b ≤ 58590)
    (h : H ≤ a + 57*b) : H < 7028847 := by omega

#print axioms all_triples_noncollinear
#print axioms all_quadruple_circle_determinants_nonzero
#print axioms exact_radius_table
#print axioms only_one_repeated_radius_value
#print axioms strict_63_count
end IndependentRadiusAudit
