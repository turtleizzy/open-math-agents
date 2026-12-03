import QuadraticThirdTangent

/-! The cubic two-division algebra of the fixed-level total-sum pencil
and the degree-two tangent construction at a symmetric point. -/
namespace ThreeCubesResearch.QuadraticTotalBaseChange

variable {F : Type*} [Field F] [CharZero F]

def twoCubic (s k q X : F) : F := X^3+q*s^2*X^2+q^2*s*k*X+q^3*k^2/4

theorem symmetric_root {s n a k q : F} (rep : 2*a^3+(s-2*a)^3=n)
    (hk : 3*k=s^3-n) :
    k=2*a*(s-a)^2 ∧ twoCubic s k q (-q*(s-a)^2)=0 ∧
    2*a*(-q*(s-a)^2) = -q*k := by
  have key : k=2*a*(s-a)^2 := by linear_combination (hk+rep)/3
  rw [key]
  unfold twoCubic
  exact ⟨rfl,by ring,by ring⟩

/-- Completing the square on the sum-plane Weierstrass model. -/
theorem untwisted_curve {s k X Y : F} (eq : Y^2+2*s*X*Y+k*Y=X^3) :
    (Y+s*X+k/2)^2=twoCubic s k 1 X := by
  unfold twoCubic
  linear_combination eq

theorem branch_factors (s q X a : F) :
    2*a^3+(s-2*a)^3-s^3 = -6*a*(s-a)^2 ∧
    9*(2*a^3+(s-2*a)^3)-s^3 = -2*(3*a-s)^2*(3*a-4*s) ∧
    twoCubic s 0 q X=X^2*(X+q*s^2) ∧
    twoCubic s (8*s^3/27) q X=(X+4*q*s^2/9)^2*(X+q*s^2/9) := by
  unfold twoCubic
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem ramification_derivatives (s a : F) :
    6*a^2-6*(s-2*a)^2 = -6*(a-s)*(3*a-s) ∧
    12*s+24*(s-2*s)= -12*s ∧
    12*(s/3)+24*(s-2*(s/3))=12*s := by
  exact ⟨by ring,by ring,by ring⟩

theorem tangent_total {l h t u w : F} :
    (2*u-l*h+h*t)/2+(2*u-l*h-h*t)/2+(w+h)=2*u+w+(1-l)*h := by ring

/-- At a level three times a cube, the symmetric point used to get a
varying total can be chosen with unequal absolute coordinates. -/
theorem three_cube_seed {v : F} (hv : v≠0) :
    2*(4*v)^3+(-5*v)^3=3*v^3 ∧ (4*v)^2≠(-5*v)^2 := by
  refine ⟨by ring,?_⟩
  intro e
  have z : 9*v^2=0 := by linear_combination -e
  exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hv)) z

omit [CharZero F] in
/-- The rational symmetric fiber above total zero is immediate. -/
theorem symmetric_at_zero {a n : F} : 2*a^3+(0-2*a)^3=n ↔ n= -6*a^3 := by
  constructor <;> intro h <;> linear_combination -h

end ThreeCubesResearch.QuadraticTotalBaseChange
