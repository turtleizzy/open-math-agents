import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Two marks of reciprocal cubic twists and the binary cubic on their plane.
All identities here are polynomial, including the inverse map up to scale. -/

namespace ThreeCubesResearch.Dec27GE.Mixed
variable {R : Type*} [CommRing R]

def level (x y z : R) := x^3+y^3+z^3
def norm (D T U V : R) := T^3+D*U^3+D^2*V^3-3*D*T*U*V
def cut (a b c d D x y T : R) := a*c*x+b*d*y+D*T
def gap (a c D : R) := D*a^3-c^3

theorem mixed (a b c d D U V T : R) (h : a^3+b^3=D) (k : c^3+d^3=D^2) :
    let x := a*U+c*V
    let y := b*U+d*V
    level x y T = norm D T U V+3*U*V*cut a b c d D x y T := by
  dsimp only [level,norm,cut]
  linear_combination U^3*h + V^3*k

theorem trace (a b c d D U V T : R) :
    let x := a*U+c*V
    let y := b*U+d*V
    D * cut a b c d D x y T =
      D^2*T+D*((a*c^2+b*d^2)*V+(a^2*c+b^2*d)*U) := by
  dsimp only [cut]
  ring

theorem gap_right (a b c d D : R) (h : a^3+b^3=D) (k : c^3+d^3=D^2) :
    gap a c D = d^3-D*b^3 := by
  unfold gap
  linear_combination D*h - k

theorem determinant (a b c d D : R) (h : a^3+b^3=D) (k : c^3+d^3=D^2) :
    (a*d)^3-(b*c)^3 = D*gap a c D := by
  unfold gap
  linear_combination a^3*k - c^3*h

set_option maxHeartbeats 600000 in
theorem trace_norm (a b c d D : R) (h : a^3+b^3=D) (k : c^3+d^3=D^2) :
    norm D (D^2) (a*c^2+b*d^2) (a^2*c+b^2*d) =
      (a*d-b*c)^3*D*gap a c D := by
  rw [mul_assoc, ← determinant a b c d D h k]
  unfold norm
  let A := a*c^2+b*d^2
  let B := a^2*c+b^2*d
  have aux (m n : R) (hm : a^3+b^3=m) (hn : c^3+d^3=n) :
      m^2*n^2 + m*A^3 + n*B^3 - 3*m*n*A*B =
        (a*d-b*c)^3*((a*d)^3-(b*c)^3) := by
    rw [← hm, ← hn]
    dsimp only [A,B]
    ring
  convert aux D (D^2) h k using 1
  dsimp only [A,B]
  ring

def X (a b c d r s : R) := a^2*d*r + b*c^2*s
def Y (a b c d r s : R) := b^2*c*r + a*d^2*s
def Z (a b c d D r s : R) := -(c*d*r+a*b*D*s)

theorem on_plane (a b c d D r s : R) (h : a^3+b^3=D) (k : c^3+d^3=D^2) :
    cut a b c d D (X a b c d r s) (Y a b c d r s) (Z a b c d D r s) = 0 := by
  unfold cut X Y Z
  linear_combination c*d*r*h + a*b*s*k

end ThreeCubesResearch.Dec27GE.Mixed

#print axioms ThreeCubesResearch.Dec27GE.Mixed.mixed
#print axioms ThreeCubesResearch.Dec27GE.Mixed.trace
#print axioms ThreeCubesResearch.Dec27GE.Mixed.gap_right
#print axioms ThreeCubesResearch.Dec27GE.Mixed.determinant
#print axioms ThreeCubesResearch.Dec27GE.Mixed.trace_norm
#print axioms ThreeCubesResearch.Dec27GE.Mixed.on_plane
