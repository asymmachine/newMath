import Mathlib.Tactic
namespace Woomou.Rumor
 theorem integer_error_rigidity (b c e f : ℝ) (q : ℤ)
     (hb : 0 ≤ b) (hc : 0 ≤ c) (hsmall : (b+1)*c < 1)
     (he : |e| ≤ c) (hf : |f| ≤ c) (h : f-b*e = q) : q=0 := by
   rcases abs_le.mp he with ⟨hel,heu⟩
   rcases abs_le.mp hf with ⟨hfl,hfu⟩
   have he1 := mul_le_mul_of_nonneg_left hel hb
   have he2 := mul_le_mul_of_nonneg_left heu hb
   have hq : (-1 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 := by constructor <;> nlinarith
   have hi : (-1 : ℤ) < q ∧ q < 1 := by exact_mod_cast hq
   omega
#print axioms integer_error_rigidity
end Woomou.Rumor
