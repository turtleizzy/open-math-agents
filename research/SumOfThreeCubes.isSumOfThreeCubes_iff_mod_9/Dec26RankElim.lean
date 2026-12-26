import Dec26RankEq

/-! If both quadratics have a nonzero linear term, coefficient elimination
gives a smaller list of alternatives. One gives a rational cube root. -/
namespace ThreeCubesResearch.RankLine

private theorem eliminate {A B C D E F x : ℚ}
    (p : A*x^2+B*x+C=0) (q : D*x^2+E*x+F=0) :
    (A*F-C*D)^2-(A*E-B*D)*(B*F-C*E)=0 := by
  have h : A*F-C*D= -(A*E-B*D)*x := by linear_combination A*q-D*p
  have i : B*F-C*E= (A*E-B*D)*x^2 := by linear_combination B*q-E*p
  rw [h,i]
  ring

def obstruction (m r : ℚ) : ℚ :=
  r^3-3*m*r^2-15*m^2*r-9*m*r-8*m^4+5*m^3-24*m^2-m

theorem cube_or_constant {m r : ℚ} (hn : ∀ x : ℚ, x^3 ≠ m) :
    obstruction m r ≠ 0 := by
  intro h
  let a := (r-m)*(2*m+1)+9*m
  let b := 3*(r-m)+(2*m+1)^2
  have he : a^3=m*b^3 := by
    unfold a b
    unfold obstruction at h
    linear_combination (m-1)*(8*m^2+20*m-1)*h
  by_cases hb : b=0
  · have ha : a=0 := by simpa [hb] using he
    apply hn ((2*m+1)/3)
    unfold b at hb
    unfold a at ha
    linear_combination ((2*m+1)*hb-3*ha)/27
  exact hn (a/b) (by rw [div_pow,div_eq_iff (pow_ne_zero 3 hb)]; exact he)

set_option maxHeartbeats 1200000 in
theorem normalized_first {m r c u v k : ℚ} (hn : ∀ x : ℚ, x^3 ≠ m)
    (h : Eqn m 1 (m-1) k 1 1 r 1 m c u v) : r=m := by
  have hm : m ≠ 0 := fun hh => hn 0 (by simp [hh])
  have hm1 : m-1 ≠ 0 := sub_ne_zero.mpr (fun hh => hn 1 (by simp [hh]))
  obtain ⟨_,_,h4,h3,h2,h1,_⟩ := equations h
  have hP : (1-4*m)*c^2+(-4*m^3-2*m^2+6*m*r+6*m)*c+
      (-3*m^4+6*m^3*r+6*m^3+m^2*r^2-2*m^2*r-3*m^2-4*m*r^2-4*m*r)=0 := by
    linear_combination (4*(m-1)*h2-((3*m*r+3*m-3*c-3*m^2)+2*(m-1)*u)*h4)/3
  have hQ : (2*m+4)*c^2+(7*m^2-6*m*r-6*m-6*r-1)*c+
      (m^4-m^3*r-m^3-6*m^2*r-m^2+4*m*r^2+7*m*r+m+2*r^2)=0 := by
    apply mul_left_cancel₀ hm
    linear_combination (-2*(m-1)*h1+(6*m*r+m-6*m*c-m^3)*h4+2*(m-1)*u*h3)/3
  have H : 4*(m-1)^6*obstruction m r*(r-m)=0 := by
    unfold obstruction
    linear_combination eliminate hP hQ
  have hf : 4*(m-1)^6*obstruction m r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hm1)) (cube_or_constant hn)
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hf)

end ThreeCubesResearch.RankLine
