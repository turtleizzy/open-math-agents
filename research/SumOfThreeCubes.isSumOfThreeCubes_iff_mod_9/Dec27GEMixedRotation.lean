import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A mixed partition of two equal sums of three cubes. -/
namespace ThreeCubesResearch.Dec27GE.MixedRotation

def Q (x y : ℤ) := x^2-x*y+y^2

theorem gradient (x y z a b c : ℤ)
    (h₁ : x*Q x y+z*Q z (-a)-b*Q b c = 0)
    (h₂ : y*Q x y-a*Q z (-a)-c*Q b c = 0) :
    x^3+y^3+z^3 = a^3+b^3+c^3 := by
  unfold Q at *
  linear_combination h₁ + h₂

theorem mixed_factor (x y z a b c : ℤ)
    (h₁ : x*Q x y+z*Q z (-a)-b*Q b c = 0)
    (h₂ : y*Q x y-a*Q z (-a)-c*Q b c = 0) :
    x^3+z^3+(-b)^3 = (-y)^3+a^3+c^3 ∧
    (-y)^3+a^3+c^3 = (y-x)^3+(-z-a)^3+(b-c)^3 := by
  unfold Q at *
  constructor
  · linear_combination h₁ + h₂
  · linear_combination h₁ - 2*h₂

def L (p q u a c : ℤ) := q*a^2+(2*u+1)*a*c+p*c^2
def D (p q u : ℤ) := p^3+q^3-(2*u+1)*p*q

theorem coeffs (p q u a b c z : ℤ) (h : p*q=u^2+u+1)
    (hb : b= -q*a-u*c) (hz : z= -(u+1)*a-p*c) :
    Q b c = q * L p q u a c ∧
    Q z (-a) = p * L p q u a c ∧
    2*b*z+a*b-c*z-2*a*c = (2*u+1) * L p q u a c := by
  subst b z
  unfold Q L
  refine ⟨?_,?_,?_⟩
  · linear_combination -c^2*h
  · linear_combination -a^2*h
  · linear_combination 2*a*c*h

theorem product (p q u a b c z : ℤ) (h : p*q=u^2+u+1)
    (hb : b= -q*a-u*c) (hz : z= -(u+1)*a-p*c) :
    Q (q*b-p*z) (q*c+p*a) = D p q u * L p q u a c := by
  obtain ⟨h₁,h₂,h₃⟩ := coeffs p q u a b c z h hb hz
  unfold Q at *
  unfold D
  linear_combination q^2*h₁ + p^2*h₂ - p*q*h₃

theorem cubic (p q u a b c z : ℤ) (h : p*q=u^2+u+1)
    (hb : b= -q*a-u*c) (hz : z= -(u+1)*a-p*c) :
    (q*b-p*z)^3+(q*c+p*a)^3 = D p q u * (a^3+b^3+c^3-z^3) := by
  obtain ⟨h₁,h₂,_⟩ := coeffs p q u a b c z h hb hz
  have hn := product p q u a b c z h hb hz
  unfold Q at *
  linear_combination (q*b-p*z+q*c+p*a)*hn - D p q u*((b+c)*h₁+(a-z)*h₂)

theorem lift (p q u s x y b z n : ℤ)
    (h : p*q=u^2+u+1) (hs : D p q u=s^3) (hne : s ≠ 0)
    (hx : x=q*b-p*z) (hy : y=q*((u+1)*b-q*z)+p*(-p*b+u*z))
    (hn : x^3+y^3+(s*z)^3=n*s^3) :
    (-p*b+u*z)^3+b^3+((u+1)*b-q*z)^3=n := by
  have hb : b= -q*(-p*b+u*z)-u*((u+1)*b-q*z) := by
    linear_combination -b*h
  have hz : z= -(u+1)*(-p*b+u*z)-p*((u+1)*b-q*z) := by
    linear_combination -z*h
  have h' := cubic p q u _ b _ z h hb hz
  rw [hs,← hx,← hy] at h'
  apply mul_left_cancel₀ (pow_ne_zero 3 hne)
  linear_combination hn - h'

theorem denominator_37 (b z : ℤ) :
    (-7*b+39*z)^3+(-7*(-16*b+7*z)-39*(39*b-17*z))^3+(-37*z)^3 =
      (-37)^3*((39*b-17*z)^3+b^3+(-16*b+7*z)^3) := by ring

end ThreeCubesResearch.Dec27GE.MixedRotation

#print axioms ThreeCubesResearch.Dec27GE.MixedRotation.gradient
#print axioms ThreeCubesResearch.Dec27GE.MixedRotation.mixed_factor
#print axioms ThreeCubesResearch.Dec27GE.MixedRotation.coeffs
#print axioms ThreeCubesResearch.Dec27GE.MixedRotation.product
#print axioms ThreeCubesResearch.Dec27GE.MixedRotation.cubic
#print axioms ThreeCubesResearch.Dec27GE.MixedRotation.lift
#print axioms ThreeCubesResearch.Dec27GE.MixedRotation.denominator_37
