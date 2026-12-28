import Dec28XSTriBlocks

/-! A constant direction for every target in one smooth weighted binary class. -/
namespace ThreeCubesResearch.XS.Tri

theorem order_three {n : ℤ} (hn : n≠0) : ∃ e : ℕ, ∃ m : ℤ, n=3^e*m ∧ ¬3∣m := by
  obtain ⟨e,m,u,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show n.natAbs≠0 by omega) 3 (by decide)
  have g : (n.natAbs:ℤ)=(3:ℤ)^e*m := by exact_mod_cast h
  have p : ¬(3:ℤ)∣(m:ℤ) := by exact_mod_cast u
  by_cases t : 0≤n
  · exact ⟨e,m,by omega,p⟩
  · exact ⟨e,-(m:ℤ),by rw [mul_neg]; omega,by omega⟩

structure Seed (a n t : ℤ) (e : ℕ) : Prop where
  ua : ¬3∣a
  ut : ¬3∣t
  level : ∃ c : ℤ, a*t^3+1=3^e*c ∧ ¬3∣c ∧ 3^(e+2)∣n-3^e*c

theorem get_seed {n a r : ℤ} (hn : n≠0) (ha : ¬3∣a) (hr : ¬3∣r)
    (root : 9∣a*r^3+1-n) : ∃ t : ℤ, ∃ e : ℕ, Seed a n t e := by
  obtain ⟨e,m,hm,um⟩ := order_three hn
  have hu := unit_mul ha (show ¬3∣r^2 by rw [sq]; exact unit_mul hr hr)
  obtain ⟨t,_,q,hq⟩ := ramified (a:=a) (n:=n-1) r (by omega) hu (e+2)
  have ut : ¬3∣t := by
    intro p
    have x : 3∣a*t^3 := dvd_mul_of_dvd_right (p.trans (dvd_pow_self _ (by decide : (3:ℕ)≠0))) _
    have y := dvd_mul_of_dvd_left (dvd_pow_self (3:ℤ) (by omega : e+2≠0)) q
    have z : ¬3∣a*r^3 := by
      rw [pow_succ,←mul_assoc]
      exact unit_mul hu hr
    omega
  refine ⟨t,e,ha,ut,m+9*q,?_,by omega,?_⟩
  · rw [pow_add] at hq
    linear_combination hq+hm
  · refine ⟨-q,?_⟩
    rw [pow_add]
    linear_combination hm

theorem Seed.coarse {a n t N : ℤ} {e D : ℕ} (s : Seed a n t e)
    (hd : e+2≤D) (thick : (3:ℤ)^(e+2)∣N-n) :
    ∃ B C : ℤ, |B|≤9*3^D ∧ ¬3∣B ∧ 3∣C-1 ∧ N=(a*t^3+1)*B^3+3*(3:ℤ)^D*C := by
  obtain ⟨c,eq,uc,g⟩ := s.level
  obtain ⟨w,hw⟩ := dvd_add thick g
  rw [sub_add_sub_cancel,pow_add] at hw
  let k := D+1-e
  obtain ⟨B,C,hB,u,v,p⟩ := base_block uc (m:=c+9*w) (by omega) (k:=k)
    (by unfold k; omega)
  refine ⟨B,C,?_,u,v,?_⟩
  · have h := pow_le_pow_right₀ (by decide : (1:ℤ)≤3)
      (by unfold k; omega : k+1≤D+2)
    rw [pow_add _ _ 2] at h
    have := pow_pos (by decide : (0:ℤ)<3) D
    omega
  · rw [eq,←pow_succ',show D+1=e+k by unfold k; omega,pow_add]
    linear_combination hw + (3:ℤ)^e*p

#print axioms get_seed
#print axioms Seed.coarse
end ThreeCubesResearch.XS.Tri
