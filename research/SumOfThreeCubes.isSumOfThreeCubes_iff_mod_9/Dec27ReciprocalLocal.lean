import Dec27ReciprocalTame

/-! All-prime integral tests for the diagonal equation before its lattice conditions. -/
namespace ThreeCubesResearch.ReciprocalPlane
open PairSumFibers

def Nine (d n : ℤ) := ∃ v : ZMod 9, (n:ZMod 9)-d*v^3=1 ∨ (n:ZMod 9)-d*v^3= -1

variable {z d n a c : ℤ}

private theorem ternary (h : (n:ZMod 9)=1 ∨ (n:ZMod 9)= -1) :
    ∃ u : ℤ_[3], u^3=n := by
  rcases h with h|h
  · have eq : n≡1 [ZMOD 9] := (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h)
    obtain ⟨k,hk⟩ := eq.symm.dvd
    exact three_lift n (1+3*k) (by omega) ⟨k^2*(1+k),by linear_combination -hk⟩
  · have eq : n≡-1 [ZMOD 9] := (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h)
    obtain ⟨k,hk⟩ := eq.symm.dvd
    exact three_lift n (-1+3*k) (by omega) ⟨k^2*(-1+k),by linear_combination -hk⟩

private theorem lift_nine (h : Nine d n) :
    ∃ u v : ℤ_[3], u^3+(d:ℤ_[3])*v^3=n := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨u,hu⟩ := ternary (n:=n-d*(v.val:ℤ)^3) (by simpa using hv)
  refine ⟨u,v.val,?_⟩
  push_cast at hu
  linear_combination hu

theorem oriented (ha : 3∣a) (hac : IsCoprime a c) :
    ((H a c d : ℤ):ZMod 9)=1 ∨ ((H a c d : ℤ):ZMod 9)= -1 := by
  have hc : ¬3∣c := by
    obtain ⟨r,s,eq⟩ := hac
    intro bad
    have hd : 3∣(1:ℤ) := eq ▸ dvd_add (dvd_mul_of_dvd_right ha r) (dvd_mul_of_dvd_right bad s)
    exact (by decide : ¬3∣(1:ℤ)) hd
  obtain ⟨k,hk⟩ := ha
  have za : (a:ZMod 9)^3=0 := by
    rw [hk,Int.cast_mul,mul_pow]
    rw [show ((3:ℤ):ZMod 9)^3=0 by decide,zero_mul]
  have zc : (c:ZMod 9)^3=1 ∨ (c:ZMod 9)^3= -1 := by
    have h : c^3%9=(c%9)^3%9 :=
      Int.ModEq.pow 3 (show c≡c%9 [ZMOD 9] by simp [Int.ModEq])
    have lo := Int.emod_nonneg c (by decide : (9:ℤ)≠0)
    have hi := Int.emod_lt_of_pos c (by decide : (0:ℤ)<9)
    have g : c^3%9=1 ∨ c^3%9=8 := by
      interval_cases e : c%9 <;> norm_num [e] at h <;> omega
    rw [←Int.cast_pow]
    rcases g with g|g
    · exact Or.inl (by simpa using (ZMod.intCast_eq_intCast_iff _ 1 9).mpr g)
    · exact Or.inr (by simpa only [Int.cast_neg,Int.cast_one] using (ZMod.intCast_eq_intCast_iff (c^3) (-1) 9).mpr (by exact g))
  unfold H
  push_cast
  rcases zc with f|f
  · right;rw [za,f];ring
  · left;rw [za,f];ring

theorem local_all (h3 : Nine d n) (h7 : Seven d n) (hn : n=z^3+d)
    (hzd : IsCoprime z d) (hac : IsCoprime a c) (ha : 3∣a)
    (p : ℕ) [Fact p.Prime] :
    ∃ u v : ℤ_[p], u^3+(d:ℤ_[p])*v^3=↑(n*H a c d) := by
  by_cases hp : p=3
  · subst p
    apply lift_nine
    obtain ⟨v,hv⟩ := h3
    rcases oriented (d:=d) ha hac with e|e
    · exact ⟨v,by rw [Int.cast_mul,e,mul_one];exact hv⟩
    · refine ⟨-v,?_⟩
      rw [Int.cast_mul,e]
      rcases hv with hv|hv
      · right;linear_combination -hv
      · left;linear_combination -hv
  · exact local_tame hp h7 hn hzd hac

#print axioms local_all
end ThreeCubesResearch.ReciprocalPlane
