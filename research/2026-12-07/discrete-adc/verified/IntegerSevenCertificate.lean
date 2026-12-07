import Mathlib.Tactic
namespace E827IntegerSeven
abbrev Pt := ℚ × ℚ
def A : Pt := (401,40)
def B : Pt := (-401,-40)
def C : Pt := (399,304)
def D : Pt := (152,247)
def E : Pt := (551,380)
def F : Pt := (399,0)
def G : Pt := (-399,0)
def cross (a b c : Pt) : ℚ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def sqdist (a b : Pt) : ℚ := (a.1-b.1)^2+(a.2-b.2)^2
def radiusSq (a b c : Pt) : ℚ := sqdist a b*sqdist b c*sqdist c a/(4*(cross a b c)^2)
def normSq (a : Pt) : ℚ := a.1^2+a.2^2
def circleDet (a b c d : Pt) : ℚ :=
 let x:=a.1-d.1;let y:=a.2-d.2;let z:=normSq a-normSq d
 let u:=b.1-d.1;let v:=b.2-d.2;let w:=normSq b-normSq d
 let r:=c.1-d.1;let s:=c.2-d.2;let t:=normSq c-normSq d
 x*(v*t-w*s)-y*(u*t-w*r)+z*(u*s-v*r)
def Bad (S : Finset Pt) : Prop :=
 ∃ a∈S,∃ b∈S,∃ c∈S,∃ d∈S,∃ e∈S,
 ({a,b,c}:Finset Pt).card=3 ∧ ({a,d,e}:Finset Pt).card=3 ∧
 ({a,b,c}:Finset Pt)≠{a,d,e} ∧ radiusSq a b c=radiusSq a d e

theorem noncollinear35 :
 cross A B C≠0 ∧
 cross A B D≠0 ∧
 cross A B E≠0 ∧
 cross A B F≠0 ∧
 cross A B G≠0 ∧
 cross A C D≠0 ∧
 cross A C E≠0 ∧
 cross A C F≠0 ∧
 cross A C G≠0 ∧
 cross A D E≠0 ∧
 cross A D F≠0 ∧
 cross A D G≠0 ∧
 cross A E F≠0 ∧
 cross A E G≠0 ∧
 cross A F G≠0 ∧
 cross B C D≠0 ∧
 cross B C E≠0 ∧
 cross B C F≠0 ∧
 cross B C G≠0 ∧
 cross B D E≠0 ∧
 cross B D F≠0 ∧
 cross B D G≠0 ∧
 cross B E F≠0 ∧
 cross B E G≠0 ∧
 cross B F G≠0 ∧
 cross C D E≠0 ∧
 cross C D F≠0 ∧
 cross C D G≠0 ∧
 cross C E F≠0 ∧
 cross C E G≠0 ∧
 cross C F G≠0 ∧
 cross D E F≠0 ∧
 cross D E G≠0 ∧
 cross D F G≠0 ∧
 cross E F G≠0 := by norm_num [cross,A,B,C,D,E,F,G]

theorem nonconcyclic35 :
 circleDet A B C D≠0 ∧
 circleDet A B C E≠0 ∧
 circleDet A B C F≠0 ∧
 circleDet A B C G≠0 ∧
 circleDet A B D E≠0 ∧
 circleDet A B D F≠0 ∧
 circleDet A B D G≠0 ∧
 circleDet A B E F≠0 ∧
 circleDet A B E G≠0 ∧
 circleDet A B F G≠0 ∧
 circleDet A C D E≠0 ∧
 circleDet A C D F≠0 ∧
 circleDet A C D G≠0 ∧
 circleDet A C E F≠0 ∧
 circleDet A C E G≠0 ∧
 circleDet A C F G≠0 ∧
 circleDet A D E F≠0 ∧
 circleDet A D E G≠0 ∧
 circleDet A D F G≠0 ∧
 circleDet A E F G≠0 ∧
 circleDet B C D E≠0 ∧
 circleDet B C D F≠0 ∧
 circleDet B C D G≠0 ∧
 circleDet B C E F≠0 ∧
 circleDet B C E G≠0 ∧
 circleDet B C F G≠0 ∧
 circleDet B D E F≠0 ∧
 circleDet B D E G≠0 ∧
 circleDet B D F G≠0 ∧
 circleDet B E F G≠0 ∧
 circleDet C D E F≠0 ∧
 circleDet C D E G≠0 ∧
 circleDet C D F G≠0 ∧
 circleDet C E F G≠0 ∧
 circleDet D E F G≠0 := by norm_num [circleDet,normSq,A,B,C,D,E,F,G]

theorem all21bad :
 Bad {A,B,C,D,E} ∧
 Bad {A,B,C,D,F} ∧
 Bad {A,B,C,D,G} ∧
 Bad {A,B,C,E,F} ∧
 Bad {A,B,C,E,G} ∧
 Bad {A,B,C,F,G} ∧
 Bad {A,B,D,E,F} ∧
 Bad {A,B,D,E,G} ∧
 Bad {A,B,D,F,G} ∧
 Bad {A,B,E,F,G} ∧
 Bad {A,C,D,E,F} ∧
 Bad {A,C,D,E,G} ∧
 Bad {A,C,D,F,G} ∧
 Bad {A,C,E,F,G} ∧
 Bad {A,D,E,F,G} ∧
 Bad {B,C,D,E,F} ∧
 Bad {B,C,D,E,G} ∧
 Bad {B,C,D,F,G} ∧
 Bad {B,C,E,F,G} ∧
 Bad {B,D,E,F,G} ∧
 Bad {C,D,E,F,G} := by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · refine ⟨A,by simp,B,by simp,C,by simp,B,by simp,D,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨A,by simp,B,by simp,C,by simp,B,by simp,D,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨A,by simp,B,by simp,C,by simp,B,by simp,D,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨E,by simp,A,by simp,F,by simp,B,by simp,F,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨E,by simp,A,by simp,G,by simp,B,by simp,G,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨A,by simp,B,by simp,F,by simp,B,by simp,G,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨E,by simp,A,by simp,F,by simp,B,by simp,F,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨E,by simp,A,by simp,G,by simp,B,by simp,G,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨A,by simp,B,by simp,F,by simp,B,by simp,G,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨A,by simp,B,by simp,F,by simp,B,by simp,G,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨E,by simp,C,by simp,F,by simp,D,by simp,F,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨E,by simp,C,by simp,G,by simp,D,by simp,G,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨F,by simp,C,by simp,G,by simp,D,by simp,G,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨A,by simp,E,by simp,F,by simp,E,by simp,G,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨A,by simp,E,by simp,F,by simp,E,by simp,G,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨E,by simp,C,by simp,F,by simp,D,by simp,F,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨E,by simp,C,by simp,G,by simp,D,by simp,G,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨F,by simp,C,by simp,G,by simp,D,by simp,G,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨B,by simp,E,by simp,F,by simp,E,by simp,G,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨B,by simp,E,by simp,F,by simp,E,by simp,G,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide
 · refine ⟨E,by simp,C,by simp,F,by simp,D,by simp,F,by simp,?_,?_,?_,?_⟩ <;>
     norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G] <;> decide

def points : Finset Pt := {A,B,C,D,E,F,G}
theorem seven_distinct : points.card=7 := by norm_num [points,A,B,C,D,E,F,G]

theorem enumerate_fives : points.powersetCard 5 = {{A,B,C,D,E},{A,B,C,D,F},{A,B,C,D,G},{A,B,C,E,F},{A,B,C,E,G},{A,B,C,F,G},{A,B,D,E,F},{A,B,D,E,G},{A,B,D,F,G},{A,B,E,F,G},{A,C,D,E,F},{A,C,D,E,G},{A,C,D,F,G},{A,C,E,F,G},{A,D,E,F,G},{B,C,D,E,F},{B,C,D,E,G},{B,C,D,F,G},{B,C,E,F,G},{B,D,E,F,G},{C,D,E,F,G}} := by decide

theorem every_five_bad (S : Finset Pt) (hs : S ⊆ points) (hcard : S.card=5) : Bad S := by
  have hm : S ∈ points.powersetCard 5 := Finset.mem_powersetCard.mpr ⟨hs,hcard⟩
  rw [enumerate_fives] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have hall := all21bad
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> tauto

theorem radius_table_E :
 [radiusSq A B C,radiusSq A B D,radiusSq A B E,radiusSq A C D,radiusSq A C E,radiusSq A D E,radiusSq B C D,radiusSq B C E,radiusSq B D E,radiusSq C D E] =
 [69020425/361,69020425/361,309724853561/866761,9033555625/328329,120319625/2809,40221625/841,4177116121/1369,81817345,1340184545/121,803225] := by
 norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G]

theorem unique_values_E :
 ([69020425/361,309724853561/866761,9033555625/328329,120319625/2809,40221625/841,4177116121/1369,81817345,1340184545/121,803225] : List ℚ).Pairwise (· ≠ ·) := by
 norm_num [List.pairwise_cons]

theorem radius_table_F :
 [radiusSq A B C,radiusSq A B D,radiusSq A B F,radiusSq A C D,radiusSq A C F,radiusSq A D F,radiusSq B C D,radiusSq B C F,radiusSq B D F,radiusSq C D F] =
 [69020425/361,69020425/361,26114243201/159201,9033555625/328329,6987425,2335825/49,4177116121/1369,4751449/25,1588361/9,32129] := by
 norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G]

theorem unique_values_F :
 ([69020425/361,26114243201/159201,9033555625/328329,6987425,2335825/49,4177116121/1369,4751449/25,1588361/9,32129] : List ℚ).Pairwise (· ≠ ·) := by
 norm_num [List.pairwise_cons]

theorem radius_table_G :
 [radiusSq A B C,radiusSq A B D,radiusSq A B G,radiusSq A C D,radiusSq A C G,radiusSq A D G,radiusSq B C D,radiusSq B C G,radiusSq B D G,radiusSq C D G] =
 [69020425/361,69020425/361,26114243201/159201,9033555625/328329,3528649625/19321,1179591625/5929,4177116121/1369,2399481745/10609,802122305/6561,8193698225/1681] := by
 norm_num [radiusSq,sqdist,cross,A,B,C,D,E,F,G]

theorem unique_values_G :
 ([69020425/361,26114243201/159201,9033555625/328329,3528649625/19321,1179591625/5929,4177116121/1369,2399481745/10609,802122305/6561,8193698225/1681] : List ℚ).Pairwise (· ≠ ·) := by
 norm_num [List.pairwise_cons]

theorem no_three_to_two (f : Fin 3 → Fin 2) : ¬ Function.Injective f := by
 intro h
 have hc := Fintype.card_le_of_injective f h
 norm_num at hc

#print axioms noncollinear35
#print axioms nonconcyclic35
#print axioms all21bad
end E827IntegerSeven

#print axioms E827IntegerSeven.seven_distinct
#print axioms E827IntegerSeven.enumerate_fives
#print axioms E827IntegerSeven.every_five_bad

#print axioms E827IntegerSeven.radius_table_E
#print axioms E827IntegerSeven.unique_values_E
#print axioms E827IntegerSeven.no_three_to_two
