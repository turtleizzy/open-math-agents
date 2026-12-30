import Dec30CBConic

/-! A direction-free rank-one condition and exact reconstruction of a primitive parameter. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2100000

variable {n a b c d u v g x y z : ℤ}

variable {s k : ℤ}

structure Rank (a b d s x y z : ℤ) : Prop where
  nz : s≠0
  last : s*z=d
  det : (a-s*x)*(s*y-b)=(s*x-s*y)^2

theorem Chart.rank (t : Chart a b d s k u v x y z) : Rank a b d s x y z :=
  ⟨t.nz,t.last,t.relations.2.1⟩

theorem orient {A B C : ℤ} (h : A*B=C^2) :
    ∃ u v k : ℤ, IsCoprime u v ∧ A=k*v^2 ∧ B=k*u^2 ∧ C=k*u*v := by
  by_cases i : A=0
  · subst A
    rw [zero_mul] at h
    have := eq_zero_of_pow_eq_zero h.symm
    exact ⟨1,0,B,isCoprime_one_left,by ring,by ring,by simp [this]⟩
  let g : ℤ := Int.gcd C A
  obtain ⟨u,hu⟩ := (show g ∣ C from Int.gcd_dvd_left _ _)
  obtain ⟨v,hv⟩ := (show g ∣ A from Int.gcd_dvd_right _ _)
  have gn : g≠0 := by intro r;rw [r,zero_mul] at hv;exact i hv
  have vn : v≠0 := by intro r;rw [r,mul_zero] at hv;exact i hv
  have cop : IsCoprime u v := by
    refine ⟨Int.gcdA C A,Int.gcdB C A,?_⟩
    have e : g=C*Int.gcdA C A+A*Int.gcdB C A := Int.gcd_eq_gcd_ab _ _
    apply mul_left_cancel₀ gn
    linear_combination -e-Int.gcdA C A*hu-Int.gcdB C A*hv
  have f : v*B=g*u^2 := by
    rw [hu,hv] at h
    apply mul_left_cancel₀ gn
    linear_combination h
  have vd : v ∣ g := (cop.symm.pow_right (n:=2)).dvd_of_dvd_mul_right ⟨B,f.symm⟩
  obtain ⟨k,r⟩ := vd
  rw [r] at hu hv f
  refine ⟨u,v,k,cop,by linear_combination hv,?_,by linear_combination hu⟩
  apply mul_left_cancel₀ vn
  linear_combination f

theorem Rank.chart (t : Rank a b d s x y z) :
    ∃ u v k : ℤ, Chart a b d s k u v x y z := by
  obtain ⟨u,v,k,cop,hu,hv,r⟩ := orient t.det
  refine ⟨u,v,k,cop,t.nz,?_,by linear_combination -hu,?_,t.last⟩
  · unfold H
    linear_combination hu+hv+r
  linear_combination hv

theorem Rank.product {m p q : ℤ} (t : Rank a b d s x y z) (r : Slice m p q a b c d) :
    s ∣ p^2*q*m^2*x*y := by
  obtain ⟨_,_,_,f⟩ := t.chart
  exact f.product r

theorem Rank.ellipse (t : Rank a b d s x y z) :
    3*(a+b-s*x-s*y)^2+(3*(s*x-s*y)+(a-b))^2=4*(a-b)^2 := by
  linear_combination -12*t.det

#print axioms orient
#print axioms Rank.chart
#print axioms Rank.product
#print axioms Rank.ellipse

end ThreeCubesResearch.Bridge
