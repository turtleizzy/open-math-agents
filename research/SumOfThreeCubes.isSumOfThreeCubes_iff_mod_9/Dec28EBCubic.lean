import Dec28EBWeights

namespace ThreeCubesResearch.QuadraticContact

private theorem square_impossible {k a b c d L K σ : ℚ} (nk : k≠0) (na : a≠0)
    (h₀ : k^3+3*k*d^2-4*L=0) (h₂ : 3*k*(2*b*d+c^2)-4*L=0)
    (h₃ : 6*k*(a*d+b*c)-4*K*σ^3=0)
    (h₄ : 3*k*(2*a*c+b^2)-12*K*σ^2=0)
    (h₅ : 6*k*a*b-12*K*σ=0) (h₆ : 3*k*a^2-4*K=0) : False := by
  have w := mul_ne_zero nk na
  have eb : b=3*a*σ/2 := by
    apply mul_left_cancel₀ w
    linear_combination h₅/6-σ*h₆/2
  subst b
  have ec : c=3*a*σ^2/8 := by
    apply mul_left_cancel₀ w
    linear_combination h₄/6-σ^2*h₆/2
  subst c
  have ed : d= -a*σ^3/16 := by
    apply mul_left_cancel₀ w
    linear_combination h₃/6-σ^3*h₆/6
  subst d
  have q : k^2+3*(-a*σ^3/16)^2+9*(a*σ^2)^2/64=0 := by
    apply mul_left_cancel₀ nk
    linear_combination h₀-h₂
  nlinarith [sq_pos_of_ne_zero nk,sq_nonneg (-a*σ^3/16),sq_nonneg (a*σ^2)]

theorem cubic_impossible {k a b c d L K σ : ℚ} (nk : k≠0) (na : a≠0)
    (h : ∀ t : ℚ, k^3+3*k*(a*t^3+b*t^2+c*t+d)^2 =
      4*(L*(1+t+t^2)+K*t^3*(t+σ)^3)) : False := by
  have g (t : ℚ) :
      k^3+3*k*d^2-4*L+(6*k*c*d-4*L)*t+(3*k*(2*b*d+c^2)-4*L)*t^2+
      (6*k*(a*d+b*c)-4*K*σ^3)*t^3+(3*k*(2*a*c+b^2)-12*K*σ^2)*t^4+
      (6*k*a*b-12*K*σ)*t^5+(3*k*a^2-4*K)*t^6=0 := by
    linear_combination h t
  obtain ⟨a₀,_,a₂,a₃,a₄,a₅,a₆⟩ := weights g
  exact square_impossible nk na a₀ a₂ a₃ a₄ a₅ a₆

#print axioms cubic_impossible

end ThreeCubesResearch.QuadraticContact
