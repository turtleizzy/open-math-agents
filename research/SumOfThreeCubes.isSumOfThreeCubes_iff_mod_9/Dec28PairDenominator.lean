import Dec28PairPrimitive

/-! Arbitrary rational offsets and common scale in the two mixed moment equations. -/
namespace ThreeCubesResearch.PairLift

variable {x y k : ℤ}

theorem integral (hu : Units x y) (hk : ¬3 ∣ k)
    (h t r s : ℤ) (hn : h≠0)
    (e1 : r^3+s^3=3*k*(h-t)*h^2)
    (e2 : x*r^2+y*s^2=k*(t+3*h)*(h-t))
    (e3 : (x^2*r+y^2*s)*h^2=k*(t^2+2*t*h+3*h^2)*(h-t)) : h=t := by
  by_cases hh : 3 ∣ h
  · obtain ⟨d,⟨a,ha⟩,⟨b,hb⟩⟩ := split hu hk e1 e2 e3
    obtain ⟨q,hq⟩ := show 3 ∣ t by omega
    obtain ⟨p,hp⟩ := hh
    subst h t r s
    have E : p=q := by
      refine integral hu hk p q a b (by omega) ?_ ?_ ?_
      · apply mul_left_cancel₀ (show (27:ℤ)≠0 by decide)
        linear_combination e1
      · apply mul_left_cancel₀ (show (9:ℤ)≠0 by decide)
        linear_combination e2
      · apply mul_left_cancel₀ (show (27:ℤ)≠0 by decide)
        linear_combination e3
    omega
  exact unit_case hu hk hh e1 e2 e3
termination_by h.natAbs
decreasing_by omega

theorem denominator (X Y D : ℚ) :
    ∃ h t r s : ℤ, h≠0 ∧ (t:ℚ)=D*h ∧ (r:ℚ)=X*h ∧ (s:ℚ)=Y*h := by
  refine ⟨(X.den:ℤ)*Y.den*D.den,D.num*X.den*Y.den,X.num*Y.den*D.den,Y.num*X.den*D.den,?_,?_,?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (by exact_mod_cast X.den_nz) (by exact_mod_cast Y.den_nz))
      (by exact_mod_cast D.den_nz)
  all_goals push_cast
  · rw [←Rat.mul_den_eq_num];ring
  · rw [←Rat.mul_den_eq_num];ring
  · rw [←Rat.mul_den_eq_num];ring

theorem rational (hu : Units x y) (hk : ¬3 ∣ k) (X Y D : ℚ)
    (c : X^3+Y^3=3*k*(1-D))
    (q : x*X^2+y*Y^2=k*(D+3)*(1-D))
    (l : (x:ℚ)^2*X+(y:ℚ)^2*Y=k*(D^2+2*D+3)*(1-D)) : D=1 := by
  obtain ⟨h,t,r,s,hn,ht,hr,hs⟩ := denominator X Y D
  have z : h=t := by
    refine integral hu hk h t r s hn ?_ ?_ ?_
    all_goals
      apply Int.cast_injective (α:=ℚ)
      push_cast
      rw [ht,hr,hs]
    · linear_combination (h:ℚ)^3*c
    · linear_combination (h:ℚ)^2*q
    · linear_combination (h:ℚ)^3*l
  apply mul_right_cancel₀ (show (h:ℚ)≠0 by exact_mod_cast hn)
  rw [←ht,z,one_mul]

#print axioms rational

end ThreeCubesResearch.PairLift
