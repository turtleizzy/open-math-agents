import Mathlib

/-! Eliminating a cubic, its derivative and a quadratic.  All formulas
use integral coefficients, including the degree drops. -/
namespace ThreeCubesResearch.ICN.Octant

structure Cub where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

structure Quad where
  e : ℤ
  f : ℤ
  g : ℤ

def Quad.eval (H : Quad) (x y : ℤ) := H.e*x^2 + H.f*x*y + H.g*y^2

namespace Cub

variable (F : Cub) (H : Quad)

def eval (x y : ℤ) := F.a*x^3 + F.b*x^2*y + F.c*x*y^2 + F.d*y^3
def deriv (x y : ℤ) := 3*F.a*x^2 + 2*F.b*x*y + F.c*y^2
def D := F.b^2 - 3*F.a*F.c
def N := 9*F.a*F.d - F.b*F.c
def delta := 27*F.a^2*F.d^2 - 18*F.a*F.b*F.c*F.d +
  4*F.a*F.c^3 + 4*F.b^3*F.d - F.b^2*F.c^2

structure Hit (q m t : ℤ) : Prop where
  val : q ∣ m * F.eval t 1
  grd : q ∣ m * F.deriv t 1
  ext : q ∣ m * H.eval t 1

variable {F H} {q m t : ℤ}

theorem delta_dvd (i : F.Hit H q m t) : q ∣ m * F.delta := by
  let b := 3*F.a*t+F.b
  let c := F.deriv t 1
  let d := F.eval t 1
  have id : m * F.delta =
      (4*b^3 + 27*F.a^2*d - 18*F.a*b*c)*(m*d) +
      (4*F.a*c^2-b^2*c)*(m*c) := by
    unfold b c d eval deriv delta
    ring
  rw [id]
  exact dvd_add (dvd_mul_of_dvd_right i.val _) (dvd_mul_of_dvd_right i.grd _)

theorem combination (i : F.Hit H q m t) : q ∣ m * (F.N - 2*F.D*t) := by
  have id : m * (F.N - 2*F.D*t) =
      9*F.a*(m*F.eval t 1) - (3*F.a*t+F.b)*(m*F.deriv t 1) := by
    unfold eval deriv D N
    ring
  rw [id]
  exact dvd_sub (dvd_mul_of_dvd_right i.val _) (dvd_mul_of_dvd_right i.grd _)

theorem quadratic_dvd (i : F.Hit H q m t) :
    q ∣ m * H.eval F.N (2*F.D) := by
  have id : m * H.eval F.N (2*F.D) =
      (2*F.D)^2*(m*H.eval t 1) +
      (m*(F.N-2*F.D*t))*(H.e*(F.N+2*F.D*t)+H.f*(2*F.D)) := by
    unfold Quad.eval
    ring
  rw [id]
  exact dvd_add (dvd_mul_of_dvd_right i.ext _) (dvd_mul_of_dvd_left (combination i) _)

theorem triple_dvd (i : F.Hit H q m t) (d : F.D = 0) :
    q ∣ m * (H.eval (-F.b) (3*F.a))^2 := by
  let x := -F.b
  let y := 3*F.a
  let r := H.eval x y
  let a := H.e*(x+y*t)+H.f*y
  have s : (x-y*t)^2 = 3*F.a*F.deriv t 1 := by
    unfold x y deriv
    unfold D at d
    linear_combination d
  have id : m*r^2 =
      (2*r-y^2*H.eval t 1)*y^2*(m*H.eval t 1) +
      (3*F.a*a^2)*(m*F.deriv t 1) := by
    rw [show (3*F.a*a^2)*(m*F.deriv t 1) = m*a^2*(x-y*t)^2 by rw [s]; ring]
    unfold r a Quad.eval
    ring
  change q ∣ m*r^2
  rw [id]
  exact dvd_add (dvd_mul_of_dvd_right i.ext _) (dvd_mul_of_dvd_right i.grd _)

theorem double_equations (z : F.delta = 0) :
    F.eval F.N (2*F.D) = 0 ∧ F.deriv F.N (2*F.D) = 0 := by
  unfold eval deriv N D
  unfold delta at z
  constructor
  · linear_combination (27*F.a^2*F.d-9*F.a*F.b*F.c+2*F.b^3)*z
  · linear_combination 9*F.a*z

theorem triple_equations (z : F.delta = 0) (d : F.D = 0) (a : F.a ≠ 0) :
    F.eval (-F.b) (3*F.a) = 0 ∧ F.deriv (-F.b) (3*F.a) = 0 := by
  have t := (double_equations z).2
  rw [d] at t
  simp [deriv] at t
  have n : F.N = 0 := by grind
  unfold eval deriv
  unfold N at n
  unfold D at d
  constructor
  · linear_combination F.a*(3*F.a*n+2*F.b*d)
  · linear_combination -3*F.a*d

#print axioms delta_dvd
#print axioms quadratic_dvd
#print axioms triple_dvd
#print axioms double_equations
#print axioms triple_equations

end Cub
end ThreeCubesResearch.ICN.Octant
