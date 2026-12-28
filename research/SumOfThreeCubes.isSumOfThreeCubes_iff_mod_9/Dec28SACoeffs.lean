import Dec26GridCubic

/-!
Normalized norm polynomials for the skew-return calculation. Write
`n = k^3 x`, `r = k^2 y`, and use the basis `1, θ/k, θ^2/k^2`.
The two coordinates of the relative cubic norm are taken in the basis
`1, J` with `J^2 = -3`.
-/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid

variable {K : Type*} [CommRing K]

def a (x : K) := 1 + 8*x
def b (x : K) := 1 - x
def delta (x : K) := 4*b x
def u (x : K) := 1 + 8*x^2
def v (x : K) := 1 + 88*x - 8*x^2
def alpha (x : K) := u x * v x
def omega (x : K) := a x ^ 3 - x * delta x ^ 3
def h (x : K) := 1 + 22*x + 4*x^2
def F (x : K) := (5+4*x)*(1-44*x+16*x^2)
def L (x : K) := 27*u x ^ 2*v x
def phi (x : K) := 64*x^4 + 896*x^3 - 120*x^2 - 112*x + 1

theorem alpha_eq (x : K) : alpha x = a x ^ 3 + x * delta x ^ 3 := by
  unfold alpha u v a delta b
  ring

theorem omega_eq (x : K) : omega x = (1-20*x-8*x^2)^2 := by
  unfold omega a delta b
  ring

def G₀ (x : K) := alpha x ^ 2 * omega x
def G₁ (x : K) := 9*a x ^ 2 * (omega x ^ 2 + x*delta x ^ 3*a x ^ 3)
def G₂ (x : K) := 27*a x ^ 4 * omega x
def G₃ (x : K) := 27*a x ^ 6

def E₀ (x : K) := alpha x ^ 2
def E₁ (x : K) := -108*x*(1152*x^5-3712*x^4-3296*x^3-744*x^2+52*x-13)
def E₂ (x : K) := 108*x*(2*x+1)*a x*v x
def E₃ (x : K) := 27*a x ^ 3

def I₀ (x : K) := -3*alpha x*(96*x^3+16*x^2-32*x+1)
def I₁ (x : K) := 3*u x*(64*x^4-5344*x^3-1416*x^2+140*x-5)
def I₂ (x : K) := -27*a x ^ 2*u x

def evalG (x R : K) := G₀ x + G₁ x*R + G₂ x*R^2 + G₃ x*R^3
def evalE (x R : K) := E₀ x + E₁ x*R + E₂ x*R^2 + E₃ x*R^3
def evalI (x R : K) := I₀ x + I₁ x*R + I₂ x*R^2

/-- Real coordinate of the norm of `(r,s,t) + J*(i,j,l)`. -/
def realNorm (n r s t i j l : K) :=
  r^3 - 9*r*i^2 + n*(s^3 - 9*s*j^2) + n^2*(t^3 - 9*t*l^2) -
    3*n*(r*s*t - 3*(r*j*l+i*s*l+i*j*t))

/-- Coordinate of `J` in the same norm. -/
def imagNorm (n r s t i j l : K) :=
  3*r^2*i - 3*i^3 + n*(3*s^2*j - 3*j^3) + n^2*(3*t^2*l - 3*l^3) -
    3*n*(r*s*l+r*j*t+i*s*t - 3*i*j*l)

theorem normG_eq (x y : K) :
    N x ⟨omega x+3*a x ^ 2*y^2,delta x*a x ^ 2,-delta x ^ 2*a x⟩ =
      evalG x (y^2) := by
  unfold N evalG G₀ G₁ G₂ G₃
  rw [alpha_eq]
  unfold omega
  ring

set_option maxHeartbeats 1200000 in
theorem real_eq (x y : K) :
    realNorm x (a x ^ 2+3*a x*y^2) (-a x*delta x) (delta x ^ 2)
      (y*(-a x+2*x*delta x)) (y*(2*a x-delta x)) (y*(2*a x+2*delta x)) =
      evalE x (y^2) := by
  unfold realNorm evalE E₀ E₁ E₂ E₃ alpha u v a delta b
  ring

set_option maxHeartbeats 1200000 in
theorem imag_eq (x y : K) :
    imagNorm x (a x ^ 2+3*a x*y^2) (-a x*delta x) (delta x ^ 2)
      (y*(-a x+2*x*delta x)) (y*(2*a x-delta x)) (y*(2*a x+2*delta x)) =
      y*evalI x (y^2) := by
  unfold imagNorm evalI I₀ I₁ I₂ alpha u v a delta b
  ring

#print axioms alpha_eq
#print axioms omega_eq
#print axioms normG_eq
#print axioms real_eq
#print axioms imag_eq

end ThreeCubesResearch.CubicBalance.SkewAlgebra
