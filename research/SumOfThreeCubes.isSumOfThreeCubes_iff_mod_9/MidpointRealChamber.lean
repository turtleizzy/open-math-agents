import MidpointRationalBoundary
import FixedSourceTangentQuartic

/-! A real direction cone for every Richmond point with splitting at the
source and no real residual intersection at any rational Fermat flex. -/
namespace ThreeCubesResearch.MidpointRealChamber

def disc (x y z a b c : ℝ) :=
  9*(x*a^2+y*b^2+z*c^2)^2-12*(x^2*a+y^2*b+z^2*c)*(a^3+b^3+c^3)

theorem at_flex (a b c : ℝ) :
    disc 1 (-1) 0 a b c = -3*(a+b)*((a+b)^3+4*c^3) := by
  dsimp [disc];ring

theorem at_richmond (t : ℝ) : disc ((t+1)*(t^2-t+1)) (3*t-(t+1)*(t^2-t+1))
    (3*t*(1-t)) (-1) 1 1=9*t*(5*t^3-12*t^2+12*t+8) := by
  dsimp [disc];ring

theorem richmond_positive (t : ℝ) (ht : 3≤t ∨ t≤ -3) :
    0<disc ((t+1)*(t^2-t+1)) (3*t-(t+1)*(t^2-t+1)) (3*t*(1-t)) (-1) 1 1 := by
  rw [at_richmond]
  rcases ht with ht|ht
  · have p : 0<5*t^3-12*t^2+12*t+8 := by
      nlinarith only [mul_nonneg (sq_nonneg t) (show 0≤5*t-12 by linarith),ht]
    exact mul_pos (by linarith) p
  · have neg : 5*t^3-12*t^2+12*t+8<0 := by
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show t≤0 by linarith) (sq_nonneg t),sq_nonneg t,ht]
    exact mul_pos_of_neg_of_neg (by linarith) neg

theorem negative_flexes (e : ℝ) (he : 0<e) :
    disc 1 (-1) 0 (-1) (1+e) (1+2*e)<0 ∧
    disc 1 0 (-1) (-1) (1+e) (1+2*e)<0 ∧
    disc 0 1 (-1) (-1) (1+e) (1+2*e)<0 := by
  have one : 0<1+e := by linarith
  have two : 0<1+2*e := by linarith
  have p : 0<(2+3*e)^3-4 := by
    nlinarith only [sq_nonneg e,he,pow_pos he 3]
  constructor
  · rw [at_flex,show -1+(1+e)=e by ring]
    exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
  constructor
  · have eq : disc 1 0 (-1) (-1) (1+e) (1+2*e)=
        -3*(2*e)*((2*e)^3+4*(1+e)^3) := by dsimp [disc];ring
    rw [eq]
    exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
  · have eq : disc 0 1 (-1) (-1) (1+e) (1+2*e)=
        -3*(2+3*e)*((2+3*e)^3-4) := by dsimp [disc];ring
    rw [eq]
    exact mul_neg_of_neg_of_pos (by linarith) p

#print axioms richmond_positive
#print axioms negative_flexes
end ThreeCubesResearch.MidpointRealChamber
