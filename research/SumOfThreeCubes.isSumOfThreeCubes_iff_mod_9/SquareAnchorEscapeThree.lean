import CubicSquareDenominatorCover

namespace ThreeCubesResearch.SquareAnchorEscapeThree

open ThreeCubesResearch.CubicSquareDenominatorCover

variable {R : Type*} [CommRing R]

def scaledX (p A b c d z y : R) : R :=
  z^4 - 2*A*c*z^2*y^2 - 8*p*A^2*d*z*y^3 + A^2*(c^2-4*b*d)*y^4

def scaledY (p A b c d z y : R) : R :=
  4*A*y*(p*z^3+b*z^2*y+p*A*c*z*y^2+p^2*A^2*d*y^3)

theorem exact_scaling (p A b c d z y : R) :
    let a := p^2*A
    quarticX b (a*c) (a^2*d) (p*z) y = p^4*scaledX p A b c d z y ∧
      a*quarticY b (a*c) (a^2*d) (p*z) y = p^4*scaledY p A b c d z y := by
  dsimp [quarticX,quarticY,cubic,scaledX,scaledY]
  constructor <;> ring

theorem finite_test : ∀ (A b c d z y : ZMod 3),
    A ≠ 0 → b ≠ 0 → z ≠ 0 → y ≠ 0 →
    let U := scaledX 0 A b c d z y
    let V := scaledY 0 A b c d z y
    V ≠ 0 ∧ (b*U^2*V+c*U*V^2+d*V^3 ≠ 0 ↔ c^2-4*b*d ≠ 1) := by decide

/-- Every 3-integral hard-level point has one nonzero common reduction. -/
theorem integral_residues : ∀ (x y z : ZMod 9),
    (x^3+y^3+z^3=3 ∨ x^3+y^3+z^3=6) →
    x.val % 3 = y.val % 3 ∧ y.val % 3 = z.val % 3 ∧ x.val % 3 ≠ 0 := by decide

/-- A primitive point at infinity has precisely two unit coordinates. -/
theorem pole_residues : ∀ (x y z : ZMod 9), x^3+y^3+z^3=0 →
    (x.val % 3 ≠ 0 ∨ y.val % 3 ≠ 0 ∨ z.val % 3 ≠ 0) →
    (x.val%3=0 ∧ y.val%3≠0 ∧ z.val%3≠0) ∨
    (y.val%3=0 ∧ x.val%3≠0 ∧ z.val%3≠0) ∨
    (z.val%3=0 ∧ x.val%3≠0 ∧ y.val%3≠0) := by decide

theorem no_integral_in_polar : ∀ (a b e : ZMod 3), a ≠ 0 → b ≠ 0 → e ≠ 0 →
    a^2*e+b^2*e ≠ 0 := by decide

theorem smooth_affine_center : ∀ (x y z e : ZMod 3), e ≠ 0 → x+y+z=0 →
    (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
    (x*y*z=0 → e*(x^2+y^2+z^2)≠0) ∧ (x*y*z≠0 → x=y ∧ y=z) := by decide

/-- Finite projective ratio comparison after choosing the other two lines as coordinates. -/
theorem ratio_separates : ∀ (a b A B c : ZMod 3),
    a ≠ 0 → b ≠ 0 → A ≠ 0 → B ≠ 0 → a*B ≠ A*b → c ≠ 0 →
    a*B ≠ c^2*(A*b) := by decide

#print axioms integral_residues
#print axioms pole_residues
#print axioms no_integral_in_polar
#print axioms smooth_affine_center
#print axioms ratio_separates
#print axioms exact_scaling
#print axioms finite_test
end ThreeCubesResearch.SquareAnchorEscapeThree
