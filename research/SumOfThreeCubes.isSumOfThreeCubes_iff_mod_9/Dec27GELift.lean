import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Rat

/-! For a cubic pair sum d, lift the congruence of the three cubes to d². -/
namespace ThreeCubesResearch.Dec27GE.Lift

def U (n s w r : ℚ) := s - n*w^2*r/(2*s) + w*r^2
def C (n s w : ℚ) := s^2 - n^2*w^3/s
def T (n s w : ℚ) := 2*s*w + n^2*w^4/(4*s^2)
def W (n s w r : ℚ) := w^2*r - n*w^3/s

theorem square (n s w r : ℚ) (hs : s ≠ 0) :
    U n s w r ^ 2 = C n s w + T n s w * r^2 + (r^3 - n)*W n s w r := by
  unfold U C T W
  field_simp
  ring

def residual (n s w r l d : ℚ) :=
  (l^2-l+(1-T n s w ^ 3)/3)*d + (2*l-1)*U n s w r +
    T n s w ^ 2 * r - 3*C n s w * W n s w r

theorem identity (n s w r l d : ℚ) (hs : s ≠ 0) (hd : r^3 - n = -3*C n s w*d) :
    (U n s w r+l*d)^3 + (d-(U n s w r+l*d))^3 + (r-T n s w*d)^3 =
      n + 3*d^2*residual n s w r l d := by
  unfold residual
  have hu := square n s w r hs
  rw [hd] at hu
  linear_combination 3*d*hu + hd

theorem transfer (n s w r l d : ℚ) (hs : s ≠ 0) (hd : r^3 - n = -3*C n s w*d)
    (he : residual n s w r l d = 0) :
    (U n s w r+l*d)^3 + (d-(U n s w r+l*d))^3 + (r-T n s w*d)^3 = n := by
  rw [identity n s w r l d hs hd,he,mul_zero,add_zero]

#print axioms square
#print axioms identity
#print axioms transfer

end ThreeCubesResearch.Dec27GE.Lift
