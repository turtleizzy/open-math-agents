import Dec26PellDescent

/-! Rational abscissas on the Mordell curve and the quartic condition on the slope. -/
namespace ThreeCubesResearch.PellReturn

theorem mordell_one {t y : ℚ} (h : y^2=t^3+1) : t= -1 ∨ t=0 ∨ t=2 := by
  by_cases ht : t= -1
  · exact Or.inl ht
  have hp : 0 < t+1 := by
    by_contra! hle
    have hn : t+1<0 := lt_of_le_of_ne hle (by intro e;apply ht;linarith)
    have hq : 0 < t^2-t+1 := by nlinarith [sq_nonneg (2*t-1)]
    linarith [mul_neg_of_neg_of_pos hn hq,sq_nonneg y]
  have he : (t+1)*(y/(t+1))^2=(t+1)^2-3*(t+1)+3 := by
    field_simp
    linear_combination h
  rcases first_curve hp he with he|he
  · right;left;linarith
  · right;right;linarith

theorem quartic_slope {s r : ℚ} (hs : s≠0) (h : s*(s^3-1)=r^2) :
    s=1 ∨ 2*s= -1 := by
  have he : (r/s^2)^2=(-1/s)^3+1 := by
    field_simp
    linear_combination -h
  rcases mordell_one he with he|he|he
  · left
    have := (div_eq_iff hs).mp he
    linarith
  · have := (div_eq_iff hs).mp he
    linarith
  · right
    have := (div_eq_iff hs).mp he
    linarith

#print axioms mordell_one
#print axioms quartic_slope

end ThreeCubesResearch.PellReturn
