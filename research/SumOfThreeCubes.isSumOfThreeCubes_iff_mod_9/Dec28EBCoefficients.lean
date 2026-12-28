import Dec28EBOrder

namespace ThreeCubesResearch.QuadraticContact

structure Response (a b c e f g σ : ℚ) : Prop where
  one : 3*(c^2*b+g^2*f)=c^3+g^3
  two : 3*(c^2*a+g^2*e+c*b^2+g*f^2)=c^3+g^3
  three : b^3+f^3+6*(a*b*c+e*f*g)=(a^3+e^3)*σ^3
  four : a^2*c+e^2*g+a*b^2+e*f^2=(a^3+e^3)*σ^2
  five : a^2*b+e^2*f=(a^3+e^3)*σ

private theorem extract {a b c d e : ℚ}
    (f : ∀ t : ℚ, a*t+b*t^2+c*t^3+d*t^4+e*t^5=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination f 1-f (-1)/2-f 2/4+f (-2)/20+f 3/30
  · linear_combination 2*f 1/3+2*f (-1)/3-f 2/24-f (-2)/24
  · linear_combination -7*f 1/12-f (-1)/24+7*f 2/24-f (-2)/24-f 3/24
  · linear_combination -f 1/6-f (-1)/6+f 2/24+f (-2)/24
  linear_combination f 1/12+f (-1)/24-f 2/24-f (-2)/120+f 3/120

variable {a b c e f g σ : ℚ}

theorem coefficients (h : ∀ t : ℚ,
    (a*t^2+b*t+c)^3+(e*t^2+f*t+g)^3=
    (c^3+g^3)*(1+t+t^2)+(a^3+e^3)*t^3*(t+σ)^3) : Response a b c e f g σ := by
  have eq (t : ℚ) :
      (3*(c^2*b+g^2*f)-(c^3+g^3))*t+
      (3*(c^2*a+g^2*e+c*b^2+g*f^2)-(c^3+g^3))*t^2+
      (b^3+f^3+6*(a*b*c+e*f*g)-(a^3+e^3)*σ^3)*t^3+
      3*(a^2*c+e^2*g+a*b^2+e*f^2-(a^3+e^3)*σ^2)*t^4+
      3*(a^2*b+e^2*f-(a^3+e^3)*σ)*t^5=0 := by
    linear_combination h t
  obtain ⟨j,k,l,m,o⟩ := extract eq
  exact ⟨sub_eq_zero.mp j,sub_eq_zero.mp k,sub_eq_zero.mp l,by linarith,by linarith⟩

theorem Response.swap (h : Response a b c e f g σ) : Response e f g a b c σ := by
  constructor
  · linear_combination h.one
  · linear_combination h.two
  · linear_combination h.three
  · linear_combination h.four
  linear_combination h.five

theorem Response.scale (h : Response a b c e f g σ) (z : ℚ) :
    Response (a*z) (b*z) (c*z) (e*z) (f*z) (g*z) σ := by
  constructor
  · linear_combination z^3*h.one
  · linear_combination z^3*h.two
  · linear_combination z^3*h.three
  · linear_combination z^3*h.four
  linear_combination z^3*h.five

theorem Response.right_ne (h : Response a b c e f g σ) (l : c^3+g^3≠0) (k : a^3+e^3≠0) :
    e ≠ 0 := by
  intro z
  subst e
  have n : a≠0 := fun j => k (by simp [j])
  have j : b=a*σ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 n)
    linear_combination h.five
  subst b
  have u : c=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 n)
    linear_combination h.four
  subst c
  have w : f=0 := by
    apply eq_zero_of_pow_eq_zero (n:=3)
    linear_combination h.three
  subst f
  exact l (by linear_combination -h.one)

#print axioms coefficients
#print axioms Response.right_ne

end ThreeCubesResearch.QuadraticContact
