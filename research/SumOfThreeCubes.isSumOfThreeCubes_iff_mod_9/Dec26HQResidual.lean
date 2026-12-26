import Dec26HQNormal

/-! The two remaining systems have only a few arithmetic parameters. -/
namespace ThreeCubesResearch.QuarticTrace
variable {a B c e l j m : ℚ}

theorem even_data (h : Normal a 0 c e l j m) (he : e≠0) :
    let U := 8*e*l
    j=0 ∧ U^2-4*c^4+288*c*e^4=0 ∧
    128*c*m*(U-2*c^2)+(U-6*c^2)^3=0 := by
  let U := 8*e*l
  have hj : j=0 := by
    apply mul_left_cancel₀ (show 6*e≠0 by positivity)
    linear_combination h.three
  have ha : a=(U-c^2)/(12*e^2) := by
    rw [eq_div_iff (by positivity)]
    unfold U
    linear_combination -h.four
  have hG : U^2-4*c^4+288*c*e^4=0 := by
    linear_combination (norm := (rw [ha,hj]; unfold U; field_simp; ring)) -96*e^2*h.two
  refine ⟨hj,hG,?_⟩
  change 128*c*m*(U-2*c^2)+(U-6*c^2)^3=0
  apply mul_left_cancel₀ (show 9*e^4≠0 by positivity)
  linear_combination (norm := (rw [ha,hj]; unfold U; field_simp; ring))
    -288*e^4*c*(U-2*c^2)*h.zero-
      (2*U^2*c-4*U*c^3-9*U*e^4+2*c^5+18*c^2*e^4)*hG

theorem pure_data (h : Normal a B 0 e l j m) (he : e≠0) :
    l=0 ∧ 6*j=B*e^2*(9-B^2) ∧ 12*m=e^4*(B^2+3)^3 := by
  have hl : 2*l=a*e*(3-B^2) := by
    apply mul_left_cancel₀ (show 4*e≠0 by positivity)
    linear_combination h.four
  have hj : 6*j=B*e^2*(9-B^2) := by
    apply mul_left_cancel₀ he
    linear_combination h.three
  have hh : a=0 := by
    by_cases hb : B=0
    · subst B
      have hG := (even_data h he).2.1
      have h0 : 8*e*l=0 := sq_eq_zero_iff.mp (by simpa using hG)
      apply mul_right_cancel₀ (show 12*e^2≠0 by positivity)
      linear_combination h0-h.four
    apply mul_left_cancel₀ (show B*e^3*(B^2+3)^2≠0 by positivity)
    linear_combination -6*h.one-2*l*hj-B*e^2*(9-B^2)*hl
  subst a
  refine ⟨by linear_combination hl/2,hj,?_⟩
  linear_combination -3*h.zero+(6*j+B*e^2*(9-B^2))*hj

theorem even_ratio (h : Normal a 0 c e l j m) (he : e≠0) (hc : c≠0) :
    ∃ u : ℚ, j=0 ∧ 8*e*l=u*c^2 ∧ 288*e^4=c^3*(2-u)*(2+u) ∧
      128*m*(u-2)= -c^3*(u-6)^3 := by
  obtain ⟨hj,hG,hF⟩ := even_data h he
  refine ⟨8*e*l/c^2,hj,?_,?_,?_⟩
  · field_simp
  · field_simp
    linear_combination hG
  · field_simp
    linear_combination hF

#print axioms pure_data
#print axioms even_ratio
end ThreeCubesResearch.QuarticTrace
