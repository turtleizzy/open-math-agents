import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Reduction for a simple affine pole whose residue direction is the point
of the Fermat cubic itself. -/

namespace ThreeCubesResearch.Dec27GE.CubicPole

variable {R : Type*} [CommRing R]

def F (x y z : R) := x^3+y^3+z^3
def B (x y z a b c : R) := x^2*a+y^2*b+z^2*c

theorem raw (X Y Z A H C D g : R) (hd : D = F X Y Z) :
    F (D*A+g*X) (D*H+g*Y) (D*C+g*Z) =
      D^3*F A H C + 3*D^2*g*B A H C X Y Z +
      D*g^2*(g+3*B X Y Z A H C) := by
  rw [hd]
  unfold F B
  ring

theorem normalize (X Y Z A H C D g s : R) (hd : D = F X Y Z)
    (hs : g + 3*B X Y Z A H C + 2*s*D = 0) :
    g - s*D = -3*B X Y Z (A+s*X) (H+s*Y) (C+s*Z) := by
  simp only [hd, F, B] at hs ⊢
  linear_combination hs

theorem identity (X Y Z A H C D P L : R) (hd : D = F X Y Z)
    (hp : P = B X Y Z A H C) (hl : B A H C X Y Z = L*D) :
    F (D*A+(-3*P)*X) (D*H+(-3*P)*Y) (D*C+(-3*P)*Z) =
      D^3*(F A H C - 9*L*P) := by
  rw [raw X Y Z A H C D (-3*P) hd, hl, hp]
  ring

theorem inverse (X Y Z A H C D P : R)
    (hd : D = F X Y Z) (hp : P = B X Y Z A H C) :
    B X Y Z (D*A - 3*P*X) (D*H - 3*P*Y) (D*C - 3*P*Z) = -2*D*P := by
  rw [hd, hp]
  unfold B F
  ring

theorem paired_same (X Y Z : R) :
    F (X-2*Y) (Y-2*X) Z - 9*B X Y Z (X-2*Y) (Y-2*X) Z =
      -8*((X-2*Y)*(X+Y)*(2*X-Y)+Z^3) := by
  unfold F B
  ring

theorem paired_opposite (X Y Z : R) :
    F (X-2*Y) (2*X-Y) Z - 9*B X Y Z (X-2*Y) (2*X-Y) Z =
      -8*Z^3 := by
  unfold F B
  ring

theorem sum_numerator (h d z j k w : R) :
    F (h+d) (h-d) (2*z) * j -
      3*h*B (h+d) (h-d) (2*z) (j+k) (j-k) (2*w) =
    (8*z^3-4*h^3)*j -12*h^2*d*k -24*h*z^2*w := by
  unfold F B
  ring

#print axioms raw
#print axioms normalize
#print axioms identity
#print axioms inverse
#print axioms paired_same
#print axioms paired_opposite
#print axioms sum_numerator

end ThreeCubesResearch.Dec27GE.CubicPole
