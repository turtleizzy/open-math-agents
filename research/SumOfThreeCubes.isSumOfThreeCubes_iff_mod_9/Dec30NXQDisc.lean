import Dec30NXQWild

/-! A tangent on the curve at infinity gives simultaneous norm and reality identities for Pell solutions. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual CubicJacobi CubicLocal CubicFrobenius QuadraticAlgebra

set_option maxHeartbeats 2000000

namespace Tangent

def disc (h k : ℤ) := h*(h^3+4*k^3)
def line (h k x y : ℤ) : Eis := ⟨x+h*(h+2*k)*y,2*h*(h+2*k)*y⟩

variable {h k x y : ℤ}

theorem line_norm (e : x^2-disc h k*y^2=1) :
    (line h k x y).norm=1+4*h*(h+k)^3*y^2 := by
  unfold disc at e
  rw [norm_formula]
  dsimp [line]
  linear_combination e

theorem line_good (e : x^2-disc h k*y^2=1) (a : 3∣h+k) :
    Good (2*h^2*y) (line h k x y) := by
  constructor
  · rw [line_norm e]
    exact ⟨-(2*h*(h+k)*y),2*h^2*y,by ring⟩
  · rw [line_norm e]
    exact ⟨8*(h+k)^6*y^3,1-4*h*(h+k)^3*y^2,by ring⟩
  · obtain ⟨b,i⟩ := a
    rw [line_norm e,i]
    intro t
    have u : 3∣4*h*(3*b)^3*y^2 := ⟨36*h*b^3*y^2,by ring⟩
    omega
  intro p hp t
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=2)
  rw [show (line h k x y).im^2=2*h^2*y*(2*(h+2*k)^2*y) by dsimp [line];ring]
  exact dvd_mul_of_dvd_left t _

#print axioms line_good
end Tangent

end ThreeCubesResearch.NX
