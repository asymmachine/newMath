import Mathlib.Tactic
namespace Woomou.Rumor
 def seq (b n z : ℕ) : ℕ → ℕ
 | 0 => z
 | k+1 => b * seq b n z k % (n+k+1)
 theorem zero_absorbing (b n z k : ℕ) (h : seq b n z k = 0) :
     ∀ t, seq b n z (k+t) = 0 := by
   intro t
   induction t with
   | zero => simpa using h
   | succ t ih =>
     change b * seq b n z (k+t) % (n+(k+t)+1) = 0
     rw [ih,Nat.mul_zero,Nat.zero_mod]
 theorem small_offset (b n z : ℕ) (hb : 1 < b) (hn : 0 < n) (hnb : n < b) :
     ∃ k, seq b n z k = 0 := by
   refine ⟨b-n, ?_⟩
   obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show b-n ≠ 0 by omega)
   rw [hk,seq]
   have he : n+k+1=b := by omega
   rw [he,Nat.mul_mod_right]
 theorem shift (b n z k t : ℕ) :
     seq b (n+k) (seq b n z k) t = seq b n z (k+t) := by
   induction t with
   | zero => simp only [seq,Nat.add_zero]
   | succ t ih =>
     change b * seq b (n+k) (seq b n z k) t % (n+k+t+1) =
       b * seq b n z (k+t) % (n+(k+t)+1)
     rw [ih]
     congr 1 <;> omega
 theorem checkpoint (b n z C : ℕ) (h : n < b*C) :
     ∃ r, r<C ∧ seq b n z (b*C-n) = b*r := by
   have hc : 0<C := by nlinarith
   obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show b*C-n≠0 by omega)
   refine ⟨seq b n z k % C, Nat.mod_lt _ hc, ?_⟩
   rw [hk,seq]
   have he : n+k+1=b*C := by omega
   rw [he,Nat.mul_mod_mul_left]
 theorem checkpoint_certificate (b n z C T : ℕ) (h : n < b*C)
     (cert : ∀ r, r<C → seq b (b*C) (b*r) T=0) :
     seq b n z (b*C-n+T)=0 := by
   obtain ⟨r,hr,hs⟩ := checkpoint b n z C h
   have hh := shift b n z (b*C-n) T
   rw [hs] at hh
   have hn : n+(b*C-n)=b*C := by omega
   rw [hn] at hh
   rw [← hh]
   exact cert r hr
 theorem base48 (n z : ℕ) (h : n<96) : seq 48 n z (96-n+8)=0 := by
   apply checkpoint_certificate 48 n z 2 8 h
   intro r hr
   interval_cases r <;> decide
 theorem base102774672 (n z : ℕ) (h : n<205549344) :
     seq 102774672 n z (205549344-n+16)=0 := by
   apply checkpoint_certificate 102774672 n z 2 16 h
   intro r hr
   interval_cases r <;> decide
 theorem certified_base_T32 (n z : ℕ) (h : n<39444672109101212327094720) :
     seq 19722336054550606163547360 n z (39444672109101212327094720-n+32)=0 := by
   apply checkpoint_certificate 19722336054550606163547360 n z 2 32 h
   intro r hr
   interval_cases r <;> decide
#print axioms certified_base_T32
 theorem certified_base_T64 (n z : ℕ) (h : n<4428673253000071172247945788091817338304364112904896062896039217757952) :
     seq 2214336626500035586123972894045908669152182056452448031448019608878976 n z (4428673253000071172247945788091817338304364112904896062896039217757952-n+64)=0 := by
   apply checkpoint_certificate 2214336626500035586123972894045908669152182056452448031448019608878976 n z 2 64 h
   intro r hr
   interval_cases r <;> decide
#print axioms certified_base_T64
#print axioms base102774672
#print axioms base48
#print axioms checkpoint_certificate
#print axioms shift
#print axioms small_offset
#print axioms zero_absorbing
end Woomou.Rumor
