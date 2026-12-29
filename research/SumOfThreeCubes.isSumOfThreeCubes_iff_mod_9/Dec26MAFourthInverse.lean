import Dec26MAFourth

/-! Exact inversion of the fourth point. The two twists can be replaced
by two points of a single twist and one biquadratic equation. -/
namespace ThreeCubesResearch.ReciprocalPlane.FourthPoint

variable {K : Type*} [Field K] {D m R A C x y a c d : K}

def incidence (D m A C x y : K) : Prop :=
  (m*(A*x+C*y))^2+D^2*(A*C)=D*m*(C^2*x+A^2*y)

theorem linear_iff (hD : D≠0) (ht : A^3-C^3=D) :
    X A C R=m*x ∧ Y A C R=m*y ↔
    D*R=m*(A*x+C*y) ∧ D*(R^2+A*C)=m*(C^2*x+A^2*y) := by
  constructor
  · rintro ⟨hx,hy⟩
    unfold X at hx
    unfold Y at hy
    constructor
    · linear_combination A*hx+C*hy-R*ht
    · linear_combination C^2*hx+A^2*hy-(R^2+A*C)*ht
  · rintro ⟨h1,h2⟩
    unfold X Y
    constructor
    · apply mul_left_cancel₀ hD
      linear_combination A^2*h1-C*h2+m*x*ht
    · apply mul_left_cancel₀ hD
      linear_combination A*h2-C^2*h1+m*y*ht

theorem quadratic_iff (hD : D≠0) (ht : A^3-C^3=D) :
    incidence D m A C x y ↔
      X A C (m*(A*x+C*y)/D)=m*x ∧ Y A C (m*(A*x+C*y)/D)=m*y := by
  rw [linear_iff hD ht]
  have hR : D*(m*(A*x+C*y)/D)=m*(A*x+C*y) := by rw [mul_comm]; exact div_mul_cancel₀ _ hD
  unfold incidence
  constructor
  · intro h
    refine ⟨hR,?_⟩
    apply mul_left_cancel₀ hD
    rw [←hR] at h
    linear_combination h
  · rintro ⟨_,h⟩
    rw [←hR]
    linear_combination D*h

theorem two_branches (hd : d*H a c d≠0) (ht : A^3-C^3=d*H a c d)
    (he : x^3+y^3=d*H a c d)
    (hx : X A C R=d*a*c*x) (hy : Y A C R=d*a*c*y) :
    (R^3+C^3=d*c^3 ∧ R^3+A^3=d^2*a^3) ∨
    ((-R)^3+(-A)^3=d*c^3 ∧ (-R)^3+(-C)^3=d^2*a^3) := by
  have h : (R^3+C^3)*(R^3+A^3)=(d*a*c)^3 := by
    apply mul_right_cancel₀ hd
    rw [←ht,←norm,hx,hy,mul_pow (d*a*c) x,mul_pow (d*a*c) y,←mul_add,he,ht]
  have hz : (R^3+C^3-d*c^3)*(R^3+A^3+d*c^3)=0 := by
    unfold H at ht
    linear_combination h-d*c^3*ht
  unfold H at ht
  rcases mul_eq_zero.mp hz with h₁|h₂
  · left
    constructor
    · linear_combination h₁
    · linear_combination h₁+ht
  · right
    constructor
    · linear_combination -h₂
    · linear_combination ht-h₂

theorem matching_iff (hd : d*H a c d≠0) (hm : d*a*c≠0) :
    (∃ R C A : K, R≠0 ∧ R^3+C^3=d*c^3 ∧ R^3+A^3=d^2*a^3) ↔
    ∃ A C x y : K, A^3-C^3=d*H a c d ∧ x^3+y^3=d*H a c d ∧
      A*x+C*y≠0 ∧ incidence (d*H a c d) (d*a*c) A C x y := by
  constructor
  · rintro ⟨R,C,A,hR,hc,ha⟩
    let x := X A C R/(d*a*c)
    let y := Y A C R/(d*a*c)
    have hx : X A C R=d*a*c*x := by
      unfold x
      rw [mul_comm (d*a*c),div_mul_cancel₀ _ hm]
    have hy : Y A C R=d*a*c*y := by
      unfold y
      rw [mul_comm (d*a*c),div_mul_cancel₀ _ hm]
    have ht : A^3-C^3=d*H a c d := by unfold H; linear_combination ha-hc
    obtain ⟨h1,h2⟩ := (linear_iff hd ht).mp ⟨hx,hy⟩
    refine ⟨A,C,x,y,ht,?_,?_,?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 3 hm)
      rw [mul_add,←mul_pow,←mul_pow,←hx,←hy,norm,hc,ha,ht]
      ring
    · intro hz
      rw [hz,mul_zero] at h1
      exact mul_ne_zero hd hR h1
    · unfold incidence
      rw [←h1]
      linear_combination d*H a c d*h2
  · rintro ⟨A,C,x,y,ht,he,hn,hi⟩
    obtain ⟨hx,hy⟩ := (quadratic_iff hd ht).mp hi
    have hR := div_ne_zero (mul_ne_zero hm hn) hd
    rcases two_branches hd ht he hx hy with h|h
    · exact ⟨_,C,A,hR,h⟩
    · exact ⟨_,-A,-C,neg_ne_zero.mpr hR,h⟩

#print axioms linear_iff
#print axioms quadratic_iff
#print axioms two_branches
#print axioms matching_iff
end ThreeCubesResearch.ReciprocalPlane.FourthPoint
