import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Three marked planes whose restrictions of the cubic are linearly
isomorphic. Spatial coordinates are written in pair-sum coordinates or in
integer lattice coordinates. -/
namespace ThreeCubesResearch.RadialQuadraticPlaneSwitch

def norm (a b : ℤ) := a^2+a*b+b^2
def prod (a b : ℤ) := a*b*(a+b)
def coefficient (a b : ℤ) := norm a b ^ 3-6*prod a b ^ 2
def cb (a b : ℤ) := a^2+a*b-b^2
def ca (a b : ℤ) := b^2+a*b-a^2
def cc (a b : ℤ) := -(a^2+3*a*b+b^2)

theorem three_shapes (a b : ℤ) :
    2*b^6+cb a b ^ 3=coefficient a b ∧
    2*a^6+ca a b ^ 3=coefficient a b ∧
    2*(a+b)^6+cc a b ^ 3=coefficient a b := by
  unfold ca cb cc coefficient norm prod
  constructor
  · ring
  constructor <;> ring

theorem discriminant (a b : ℤ) :
    9*coefficient a b-norm a b ^ 3 =
    2*((a-b)*(2*a+b)*(a+2*b))^2 := by
  unfold coefficient norm prod
  ring

theorem switch_identity {R : Type*} [CommRing R] (a b j k h t x y z : R)
    (hx : j*x=j^3*h+t) (hy : j*y=j^3*h-t) (hz : z=k*h)
    (hk : 2*j^6+k^3=a) (hb : b=a*h^3+6*h*t^2) :
    j^3*(x^3+y^3+z^3)=j^3*b := by
  rw [hz,hb]
  linear_combination ((j*x)^2+(j*x)*(j^3*h+t)+(j^3*h+t)^2)*hx +
    ((j*y)^2+(j*y)*(j^3*h-t)+(j^3*h-t)^2)*hy+
    j^3*h^3*hk

theorem slope_test {R : Type*} [CommRing R] (u l : R) (hl : 2*l=u^2+u-1) :
    5+8*l=(2*u+1)^2 := by linear_combination 4*hl

theorem dyadic (S h T N : ℤ) (hs : S%2=1) (hn : N=S*h^3+6*h*T^2) :
    N%4≠2 := by
  intro bad
  rcases Int.even_or_odd' h with ⟨j,hj|hj⟩
  · subst h
    obtain ⟨k,hk⟩ : 4 ∣ N := ⟨2*S*j^3+3*j*T^2, by rw [hn]; ring⟩
    omega
  · subst h
    have hh : N%2=1 := by
      rw [hn]
      have eq : S*(2*j+1)^3+6*(2*j+1)*T^2 =
        2*(4*S*j^3+6*S*j^2+3*S*j+3*(2*j+1)*T^2)+S := by ring
      omega
    omega

/-- An odd fixed prime giving integral output on dyadically integral planes. -/
theorem fortyseven_coefficients :
    (47:ℤ)^6 + 4*(-2620 : ℤ)^3 = 1 + 4*(-2482 : ℤ)^3 := by decide

theorem integer_prime_switch {R : Type*} [CommRing R] (b i j s w v : R)
    (h : b^6+4*i^3=1+4*j^3) (hw : b*v=w) :
    (b^2*s)^3+3*(b^2*s)*v^2+4*(i*s)^3 =
      s^3+3*s*w^2+4*(j*s)^3 := by
  rw [←hw]
  linear_combination s^3*h

theorem menu_coefficients :
    (17:ℤ)^6+4*120^3=1+4*198^3 ∧
    (17:ℤ)^6+4*(-184)^3=1+4*(-58)^3 ∧
    (257:ℤ)^6+4*(-56734)^3=1+4*(-47998)^3 := by decide

def val7 (j x y : ZMod 7) : ZMod 7 := x^3+y^3+(j*(x+y))^3

theorem menu_seven :
    (∀ n : ZMod 7, ∃ x y : ZMod 7, val7 198 x y=n) ∧
    (∀ n : ZMod 7, ∃ x y : ZMod 7, val7 (-47998) x y=n) ∧
    (∀ n : ZMod 7, n≠2 → n≠ -2 → ∃ x y : ZMod 7, val7 (-58) x y=n) ∧
    (∀ n : ZMod 7, n≠2 → n≠ -2 → ∃ x y : ZMod 7, val7 (-2482) x y=n) := by
  decide +kernel

theorem menu_twentyseven :
    (2+8*(-58:ℤ)^3)%27=3 ∧ (2+8*(-2482:ℤ)^3)%27=12 ∧
    (2+8*(-47998:ℤ)^3)%27=21 := by decide

end ThreeCubesResearch.RadialQuadraticPlaneSwitch

#print axioms ThreeCubesResearch.RadialQuadraticPlaneSwitch.three_shapes
#print axioms ThreeCubesResearch.RadialQuadraticPlaneSwitch.discriminant
#print axioms ThreeCubesResearch.RadialQuadraticPlaneSwitch.switch_identity
#print axioms ThreeCubesResearch.RadialQuadraticPlaneSwitch.slope_test
#print axioms ThreeCubesResearch.RadialQuadraticPlaneSwitch.dyadic

#print axioms ThreeCubesResearch.RadialQuadraticPlaneSwitch.fortyseven_coefficients
#print axioms ThreeCubesResearch.RadialQuadraticPlaneSwitch.integer_prime_switch

#print axioms ThreeCubesResearch.RadialQuadraticPlaneSwitch.menu_coefficients
#print axioms ThreeCubesResearch.RadialQuadraticPlaneSwitch.menu_seven
#print axioms ThreeCubesResearch.RadialQuadraticPlaneSwitch.menu_twentyseven
