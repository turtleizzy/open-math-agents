import Dec26GUMap

/-! A symmetric three-factor description of the product map.
The error factors through a positive definite binary quadratic. -/

namespace ThreeCubesResearch.GUSymmetric

variable {R : Type*} [CommRing R]

def A (a b c : R) := a^2-b*c
def S (a b c : R) := a+b+c
def M (a b c : R) := a*b+b*c+c*a
def G (a b c p : R) := a*A a b c*(c-b)^3-p^3
def F (a b c p : R) := G a b c p - 3*a*c*A a b c*(c-b)^2
def D (a b c f g : R) := (a-c)*g+(b-c)*f
def Z (a b c f g : R) := c*(b-a)*g+a*(b-c)*f

theorem factors (a b c : R) :
    a*b*c*(S a b c)^3-(M a b c)^3=A a b c*A b c a*A c a b := by
  unfold S M A
  ring

theorem diagonal (a b c f g : R) :
    a*b*c*(D a b c f g)^3-(Z a b c f g)^3 =
      A a b c*(a*c*(b-c)^2*(f+g)^3-a*b*(b-c)^2*f^3+
        b*c*(a-b)*(a-c)*g^3) := by
  unfold D Z A
  ring

theorem residual (a b c p q f g : R) :
    (p*f)^3+(q*g)^3+(Z a b c f g)^3-a*b*c*(D a b c f g)^3 =
      (p^3+q^3-A a b c*A b c a*A c a b)*g^3 +
      (f^2+f*g+g^2)*(F a b c p*g-G a b c p*f) := by
  unfold F G D Z A
  ring

theorem map {a b c p q : R}
    (h : p^3+q^3=A a b c*A b c a*A c a b) :
    let f := F a b c p
    let g := G a b c p
    (p*f)^3+(q*g)^3+(Z a b c f g)^3=a*b*c*(D a b c f g)^3 := by
  intro f g
  have v := residual a b c p q f g
  rw [h,sub_self,zero_mul,zero_add] at v
  apply sub_eq_zero.mp
  simpa only [←show G a b c p=g from rfl, ←show F a b c p=f from rfl,
    mul_comm (G a b c p),sub_self,mul_zero] using v

theorem linear (a b c : R) :
    b*A a b c+c*A b c a+a*A c a b=0 ∧
    c*A a b c+a*A b c a+b*A c a b=0 := by
  unfold A
  constructor <;> ring

theorem two_cubes (e f : R) :
    (e^3+f^3+3*e^2*f-6*e*f^2)^3+(-e^3-f^3+6*e^2*f-3*e*f^2)^3 =
      e*f*(e-f)*(3*(e^2-e*f+f^2))^3 := by
  ring

theorem integral {a b c p q x y z : ℤ}
    (h : p^3+q^3=A a b c*A b c a*A c a b)
    (hx : x * D a b c (F a b c p) (G a b c p) = p*F a b c p)
    (hy : y * D a b c (F a b c p) (G a b c p) = q*G a b c p)
    (hz : z * D a b c (F a b c p) (G a b c p) =
      Z a b c (F a b c p) (G a b c p))
    (hn : D a b c (F a b c p) (G a b c p)≠0) :
    x^3+y^3+z^3=a*b*c := by
  have v := map h
  dsimp only at v
  rw [←hx,←hy,←hz] at v
  apply mul_right_cancel₀ (pow_ne_zero 3 hn)
  linear_combination v

#print axioms factors
#print axioms diagonal
#print axioms residual
#print axioms integral
#print axioms two_cubes

end ThreeCubesResearch.GUSymmetric
