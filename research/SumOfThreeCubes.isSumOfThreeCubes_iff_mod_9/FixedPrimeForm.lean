import PrimeDenominatorClasses

/-! Checking all four coefficients of an explicit normalized tangent pencil.
Evaluating its denominator at the endpoints and at two more integer pairs
determines the entire cubic. -/
namespace ThreeCubesResearch.FixedPrimeForm

open CubicPath TangentPencil TangentAtInfinity PrimeDenominatorForms SumOfThreeCubes

def Certified (n : ℤ) (f : Point ℤ) : Prop :=
  f 0 ≠ 0 ∧ IsCoprime (f 0) (f 3) ∧ Irreducible (polynomial (f 0) (f 1) (f 2) (f 3)) ∧
    ∀ x y : ℤ, IsSumOfThreeCubes ((form (f 0) (f 1) (f 2) (f 3) x y)^3 * n)

/-- The projective numerator cubics for a fixed denominator and a test
that every individual affine coordinate varies along the pencil. -/
def Separated (n : ℤ) (f : Point ℤ) : Prop :=
  ∃ A B C D : Point ℤ, A 3=f 0 ∧ B 3=f 1 ∧ C 3=f 2 ∧ D 3=f 3 ∧
    (∀ x y : ℤ, On n (atBinary A B C D x y)) ∧
    ∀ j : Fin 3, A j.castSucc * D 3 ≠ A 3 * D j.castSucc

def sample (n : ℤ) (P U V : Point ℤ) (x : ℤ) := third n P (lin x 6 U V) 3

/-- A certificate whose hypotheses on concrete integer vectors all reduce
to exact arithmetic. The normalization factor at the first endpoint is three. -/
theorem of_tangent {n : ℤ} {P U V f : Point ℤ}
    (hp : On n P) (hu : mix n P U=0) (hv : mix n P V=0) (hz : U 3=0)
    (h01 : P 0^2≠P 1^2) (h02 : P 0^2≠P 2^2) (h12 : P 1^2≠P 2^2)
    (hind : minor P U V≠0) (hdiv : ∀ i, 3∣third n P U i)
    (h0 : third n P U 3=3*f 0) (h6 : IsCoprime (f 0) 6)
    (hcop : IsCoprime (f 0) (third n P V 3))
    (hpos : sample n P U V 1=3*(f 0+f 1+f 2+f 3))
    (hneg : sample n P U V (-1)=3*(-f 0+f 1-f 2+f 3))
    (hlast : sample n P U V 0=3*f 3)
    (hsep : ∀ j : Fin 3,
      third n P U j.castSucc * third n P (lin 0 6 U V) 3 ≠
      third n P U 3 * third n P (lin 0 6 U V) j.castSucc) :
    Certified n f ∧ Separated n f := by
  let A : Point ℤ := fun i => third n P U i / 3
  have hA : third n P U = scale 3 A := by
    funext i
    exact (Int.mul_ediv_cancel' (hdiv i)).symm
  have ea : A 3=f 0 := by simp [A,h0]
  obtain ⟨B,C,D,eqn,hon,hpr⟩ := normalized_tangents hp hu hv (by decide : (3:ℤ)*2=6)
    hA (ea ▸ h6) (ea ▸ hcop)
  have ev (t : ℤ) : sample n P U V t=3*(A 3*t^3+B 3*t^2+C 3*t+D 3) := by
    have e := congrFun (eqn t 1) 3
    simpa [sample,scale,atBinary] using e
  rw [ev] at hpos hneg hlast
  have ed : D 3=f 3 := by linarith
  have eb : B 3=f 1 := by linarith
  have ec : C 3=f 2 := by linarith
  have ha : f 0 ≠ 0 := by
    intro hf
    have h : IsCoprime (0:ℤ) 6 := hf ▸ h6
    norm_num [Int.isCoprime_iff_gcd_eq_one] at h
  constructor
  swap
  · refine ⟨A,B,C,D,ea,eb,ec,ed,hon,?_⟩
    intro j h
    apply hsep j
    have last (i : Fin 4) : third n P (lin 0 6 U V) i=3*D i := by
      simpa [atBinary,scale] using congrFun (eqn 0 1) i
    rw [hA,last,last]
    unfold scale
    linear_combination 9*h
  refine ⟨ha,ea ▸ ed ▸ hpr,irred_of_nonzero ha ?_,?_⟩
  · intro x y hy hbad
    apply pencil_nonzero hp hu hv hz h01 h02 h12 hind x (6*y) (mul_ne_zero (by decide) hy)
    rw [eqn]
    change 3*form (A 3) (B 3) (C 3) (D 3) x y=0
    rw [ea,eb,ec,ed,hbad,mul_zero]
  · intro x y
    let Z := atBinary A B C D x y
    refine ⟨Z 0,Z 1,Z 2,?_⟩
    have h := (hon x y).symm
    change n * (Z 3)^3 = _ at h
    have hz' : Z 3=form (f 0) (f 1) (f 2) (f 3) x y := by
      simp only [Z,atBinary,form,ea,eb,ec,ed]
    rw [hz',mul_comm] at h
    exact h

end ThreeCubesResearch.FixedPrimeForm
