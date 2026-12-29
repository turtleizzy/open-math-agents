import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Multiplication of levels from the map of lines induced by the
third intersection of the boundary tangent. -/
namespace ThreeCubesResearch.Dec26GCDual

def cub (x y z : ℤ) := x^3+y^3+z^3
def mult (r s t : ℤ) := (cub r s t)^3-54*(r*s*t)^3
def lin (r s t x y z : ℤ) :=
  (3*r^3-2*cub r s t)*r*x+(3*s^3-2*cub r s t)*s*y+(3*t^3-2*cub r s t)*t*z
def quad (r s t x y z : ℤ) :=
  let a := r*x
  let b := s*y
  let c := t*z
  cub r s t*(a^2+b^2+c^2-2*a*b-2*b*c-2*c*a)+6*(r^3*b*c+s^3*a*c+t^3*a*b)
def mapX (r s t x y z : ℤ) := (cub r s t-6*r^3)*x+3*r^2*(r*x+s*y+t*z)

set_option maxHeartbeats 1500000 in
theorem identity (r s t x y z : ℤ) :
    cub (mapX r s t x y z) (mapX s t r y z x) (mapX t r s z x y) =
    mult r s t * cub x y z - 9 * lin r s t x y z * quad r s t x y z := by
  unfold mapX mult lin quad cub
  dsimp only
  ring

theorem transfer (r s t x y z : ℤ) (h : lin r s t x y z = 0 ∨ quad r s t x y z = 0) :
    cub (mapX r s t x y z) (mapX s t r y z x) (mapX t r s z x y) =
    mult r s t * cub x y z := by
  rw [identity]
  rcases h with h | h <;> rw [h] <;> ring

theorem total (r s x y z : ℤ) :
    let t := -r-s
    mult r s t = (-cub r s t)^3 ∧
    mapX r s t x y z+mapX s t r y z x+mapX t r s z x y =
      -cub r s t*(x+y+z) ∧
    quad r s t x y z = cub r s t *
      (r^2*x^2+s^2*y^2+t^2*z^2+2*(r^2+r*s+s^2)*(x*y+y*z+z*x)) := by
  dsimp only [mult, mapX, quad, cub]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem discriminant (x y z : ℤ) :
    let p := x*y+y*z+z*x
    let a := x^2+z^2+2*p
    let b := 2*z^2+2*p
    let c := y^2+z^2+2*p
    3*(b^2-4*a*c) = 8*(x+y+z)*(cub x y z-(x+y+z)^3) := by
  dsimp only [cub]
  ring

theorem square_total_mark (U v : ℤ) :
    cub (-U) (U+v) (U-v) = U^3+6*U*v^2 := by
  unfold cub
  ring

end ThreeCubesResearch.Dec26GCDual

#print axioms ThreeCubesResearch.Dec26GCDual.identity
#print axioms ThreeCubesResearch.Dec26GCDual.transfer
#print axioms ThreeCubesResearch.Dec26GCDual.total
#print axioms ThreeCubesResearch.Dec26GCDual.discriminant
#print axioms ThreeCubesResearch.Dec26GCDual.square_total_mark
