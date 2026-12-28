import Dec27IDTotalAny

/-! A criterion for avoiding the finitely many residual flex tangencies
while choosing the second auxiliary factor. -/
namespace ThreeCubesResearch.ID.TotalDen

variable {K : Type*} [Field K] {a b c : K}

theorem flex (two : (2:K)≠0) (h0 : (1+a)*(1+b)*(1+c)=1)
    (h1 : a+b=0) (h2 : (b+c)^3=(a+c)^3) :
    a=0 ∧ b=0 ∧ c=0 ∨
      a^4+a^2+1=0 ∧ b^4+b^2+1=0 ∧ 9*c^4-3*c^2+1=0 := by
  have hb : b = -a := by linear_combination h1
  subst b
  by_cases ha : a=0
  · left
    subst a
    simp_all
  right
  have hv : a^2+3*c^2=0 := by
    apply (mul_eq_zero.mp (show (2*a)*(a^2+3*c^2)=0 from ?_)).resolve_left
      (mul_ne_zero two ha)
    linear_combination -h2
  have h3 : a^4+a^2+1=0 := by
    apply (mul_eq_zero.mp (show a^2*(a^4+a^2+1)=0 from ?_)).resolve_left (pow_ne_zero 2 ha)
    linear_combination (1-a^2)^2*hv-3*((1-a^2)*c+a^2)*h0
  refine ⟨h3,by linear_combination h3,?_⟩
  linear_combination h3-(a^2-3*c^2+1)*hv

theorem auxiliary {d e u v w : K} (hd : d≠0) (he : e≠0) :
    let a := 1/d-1
    let b := 1/e-1
    let c := d*e-1
    (1+a)*(1+b)*(1+c)=1 ∧
    (u/d+v/e+d*e*w=u+v+w ↔
      a*u+b*v+c*w=0) := by
  dsimp only
  refine ⟨by field_simp; ring,?_⟩
  constructor <;> intro h <;> linear_combination h

theorem avoid (a : ℚ) (h : a≠0) : a*(a^4+a^2+1)*(9*a^4-3*a^2+1) ≠ 0 := by
  have hh : 0 < 9*a^4-3*a^2+1 := by nlinarith [sq_nonneg (6*a^2-1)]
  exact mul_ne_zero (mul_ne_zero h (by positivity)) hh.ne'

#print axioms flex
#print axioms auxiliary
#print axioms avoid
end ThreeCubesResearch.ID.TotalDen
