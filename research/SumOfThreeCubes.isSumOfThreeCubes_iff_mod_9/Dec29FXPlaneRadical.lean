import Dec29FXGeiserField

/-! The radical eliminant of degree twelve and its four signed values. -/

namespace ThreeCubesResearch.FX.Plane
open ThreeCubesResearch.FX.Geiser
variable {R : Type*} [CommRing R]

def elim12 (a b c k n : R) : R :=
  quartic (4*n^2*(a^3*b^3+a^3*c^3+b^3*c^3))
    (16*n^4*a^3*b^3*c^3*(a^3+b^3+c^3)) (8*n^3*a^3*b^3*c^3)
    (k^3-n*(a^3+b^3+c^3))

theorem signed (u x y z n : R) :
    elim12 (u*x^2) (u*y^2) (u*z^2) (u*n) n =
      (u^3*n*(n^2-(x^3+y^3+z^3)^2)) *
      (u^3*n*(n^2-(x^3+y^3-z^3)^2)) *
      (u^3*n*(n^2-(x^3-y^3+z^3)^2)) *
      (u^3*n*(n^2-(-x^3+y^3+z^3)^2)) := by
  let a := u*x^2
  let b := u*y^2
  let c := u*z^2
  let r := 2*n*u^3*x^3*y^3
  let s := 2*n*u^3*x^3*z^3
  let t := 2*n*u^3*y^3*z^3
  have A : 4*n^2*(a^3*b^3+a^3*c^3+b^3*c^3)=r^2+s^2+t^2 := by
    unfold a b c r s t
    ring
  have B : 16*n^4*a^3*b^3*c^3*(a^3+b^3+c^3)=r^2*s^2+r^2*t^2+s^2*t^2 := by
    unfold a b c r s t
    ring
  have C : 8*n^3*a^3*b^3*c^3=r*s*t := by
    unfold a b c r s t
    ring
  change elim12 a b c (u*n) n = _
  rw [elim12,A,B,C,quartic_iso]
  congr 1
  · congr 1
    · congr 1 <;> unfold a b c r s t <;> ring
    · unfold a b c r s t
      ring
  · unfold a b c r s t
    ring

theorem stationary (u x y z n : R) (h : x^3+y^3+z^3=n) :
    elim12 (u*x^2) (u*y^2) (u*z^2) (u*n) n = 0 := by
  rw [signed,h]
  simp

theorem possible_signs [IsDomain R] {u x y z n : R} (hu : u ≠ 0) (hn : n ≠ 0)
    (he : elim12 (u*x^2) (u*y^2) (u*z^2) (u*n) n = 0) :
    n^2=(x^3+y^3+z^3)^2 ∨ n^2=(x^3+y^3-z^3)^2 ∨
    n^2=(x^3-y^3+z^3)^2 ∨ n^2=(-x^3+y^3+z^3)^2 := by
  rw [signed] at he
  simpa only [mul_eq_zero, pow_ne_zero 3 hu, hn, false_or, sub_eq_zero, or_assoc] using he

#print axioms signed
#print axioms stationary
#print axioms possible_signs
end ThreeCubesResearch.FX.Plane
