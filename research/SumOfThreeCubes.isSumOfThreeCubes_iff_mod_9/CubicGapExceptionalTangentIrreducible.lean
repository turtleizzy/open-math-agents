import CubicGapExceptionalTangentChart
import CubicGapExceptionalCubicCriteria
import PrimeDenominatorForms
import Mathlib.NumberTheory.FLT.Three

/-! Irreducibility of the actual integral diagonal-node chart at every
ordinary three-cubes center, using Fermat's theorem for exponent three. -/
namespace ThreeCubesResearch.CubicGapExceptionalTangentIrreducible
open CubicPath TangentPencil CubicGapExceptionalContraction CubicGapExceptionalTangentChart
open CubicGapExceptionalCubicCriteria PrimeDenominatorForms

theorem cubeneg {x y : ℤ} (h : x^3+y^3=0) : x= -y := by
  apply (show Odd 3 by decide).pow_injective
  linear_combination h

theorem forbidden {x y z u v w : ℤ} (xy : x^2≠y^2) (xz : x^2≠z^2) (yz : y^2≠z^2)
    (cube : u^3+v^3+w^3=0) (tan : x^2*u+y^2*v+z^2*w=0) : v=0 := by
  by_contra vn
  have zero : u=0 ∨ w=0 := by
    by_contra! nz
    exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) u v (-w) nz.1 vn (neg_ne_zero.mpr nz.2) (by linear_combination cube)
  rcases zero with h|h
  · subst u
    have nw := cubeneg (x:=w) (y:=v) (by linear_combination cube)
    rw [nw] at tan
    exact (mul_ne_zero (sub_ne_zero.mpr yz) vn) (by linear_combination tan)
  · subst w
    have nu := cubeneg (x:=u) (y:=v) (by linear_combination cube)
    rw [nu] at tan
    exact (mul_ne_zero (sub_ne_zero.mpr xy) vn) (by linear_combination -tan)

theorem nonsingular {x z : ℤ} (xn : x≠0) (zn : z≠0) (xz : x^2≠z^2) :
    q₁ x z≠0 ∧ z^6-x^6≠0 := by
  constructor
  · have sum : x^3+z^3≠0 := by intro bad; exact xz (by rw [cubeneg bad]; ring)
    have fact : q₁ x z=x*z*(x^3+z^3) := by dsimp [q₁]; ring
    rw [fact]; exact mul_ne_zero (mul_ne_zero xn zn) sum
  · intro bad
    have h : (x^2)^3=(z^2)^3 := by linear_combination -bad
    exact xz ((show Odd 3 by decide).pow_injective h)

theorem irreducible {n x y z e : ℤ} (xn : x≠0) (zn : z≠0) (xy : x^2≠y^2)
    (xz : x^2≠z^2) (yz : y^2≠z^2) :
    let a := surface n (U x z)
    let b := 3*mix n (U x z) (J x y z)
    let c := 3*mix n (J x y z) (U x z)
    let d := surface n (J x y z)
    a≠0 ∧ Irreducible (P a b c d) := by
  dsimp only
  obtain ⟨qn,top⟩ := nonsingular xn zn xz
  have az : surface n (U x z)≠0 := by rwa [leading]
  refine ⟨az,?_⟩
  have same (a b c d : ℤ) : P a b c d=polynomial a b c d := by
    dsimp [P,cubic,polynomial]; simp [Polynomial.C_eq_intCast]
  rw [same]
  apply irred_of_nonzero az
  intro s t tn bad
  let W := lin s t (U x z) (J x y z)
  have w3 : W 3=0 := by simp [W,lin,J,U,V]
  have h := binary n (U x z) (J x y z) s t
  change surface n W=cubic _ _ _ _ s t at h
  rw [show cubic _ _ _ _ s t=0 from bad] at h
  have cube : W 0^3+W 1^3+W 2^3=0 := by simpa [surface,w3] using h
  have ta := tangent n x y z e s t
  change mix n (O x y z e) W=0 at ta
  have tan : x^2*W 0+y^2*W 1+z^2*W 2=0 := by simpa [O,mix,w3] using ta
  have no := forbidden xy xz yz cube tan
  have one : W 1=t*(q₁ x z*z^2) := by simp [W,lin,J,U,V]
  rw [one] at no
  exact (mul_ne_zero tn (mul_ne_zero qn (pow_ne_zero 2 zn))) no

#print axioms irreducible
end ThreeCubesResearch.CubicGapExceptionalTangentIrreducible
