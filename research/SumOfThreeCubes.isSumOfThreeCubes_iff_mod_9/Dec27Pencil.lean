import Mathlib

/-! Detecting an exact representation by the discriminant of a binary cubic. -/
namespace ThreeCubesResearch.QuarticPencil

def L (U y k s : ℤ) := U*s+3*(k+y^2-U*y)
def H (U y k s : ℤ) := U^2-3*U*(s-y)+3*(s-y)^2-k
def value (n U y k s : ℤ) := (s*L U y k s-3*n)^2-4*n*s*H U y k s

def disc (a b c d : ℤ) :=
  b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d

def pencilDisc (n U y k s : ℤ) :=
  disc (s*k) (3*s*y^2-3*n) (-3*s*U*y+3*n) (s*U^2-3*n)

variable {n U y k s : ℤ}

theorem discriminant (hn : n=U*k+y^3) (s : ℤ) :
    pencilDisc n U y k s = -27*n^2*value n U y k s := by
  rw [hn]
  unfold pencilDisc disc value L H
  ring

theorem result (hn : n=U*k+y^3) (s : ℤ) :
    (s-y)^3+y^3+(U+y-s)^3-n=U*H U y k s := by
  rw [hn]
  unfold H
  ring

theorem direct (hn : n=U*k+y^3) (hu : U≠0)
    (h : (s-y)^3+y^3+(U+y-s)^3=n) :
    IsSquare (value n U y k s) := by
  have hh : H U y k s=0 := (mul_eq_zero.mp ((result hn s).symm.trans
    (sub_eq_zero.mpr h))).resolve_left hu
  refine ⟨s*L U y k s-3*n,?_⟩
  unfold value
  rw [hh]
  ring

theorem other_sign (U y k s : ℤ) :
    H U y k s+3*L U y k s=(U-3*y)^2+3*(s-y)^2+8*k := by
  unfold H L
  ring

#print axioms discriminant
#print axioms direct

end ThreeCubesResearch.QuarticPencil
