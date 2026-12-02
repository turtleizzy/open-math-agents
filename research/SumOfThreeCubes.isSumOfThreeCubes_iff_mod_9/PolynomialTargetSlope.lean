import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! Every integer polynomial parametrization of a linear target has slope
divisible by six. The two obstructions apply over different finite fields. -/
namespace ThreeCubesResearch.PolynomialTargetSlope
open Polynomial

private abbrev F := GaloisField 2 2

private theorem two_dvd {A B C : ℤ[X]} {m k : ℤ}
    (h : A^3+B^3+C^3=Polynomial.C m*X+Polynomial.C k) : (2:ℤ)∣m := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have card : Fintype.card F=4 := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  let i := algebraMap (ZMod 2) F
  have cubes (x : F) : ∃ z : ZMod 2, i z=x^3 := by
    by_cases zero : x=0
    · exact ⟨0,by simp [zero]⟩
    · have hz := FiniteField.pow_card_sub_one_eq_one x zero
      rw [card] at hz
      exact ⟨1,by simpa using hz.symm⟩
  by_contra hm
  have nz : (m:F)≠0 := fun h => hm ((CharP.intCast_eq_zero_iff F 2 m).mp h)
  have surj : Function.Surjective i := by
    intro y
    let t := (y-(k:F))/(m:F)
    have e := congrArg (aeval t) h
    simp only [map_add,map_pow,map_mul,aeval_X,eq_intCast,map_intCast] at e
    obtain ⟨a,ea⟩ := cubes (aeval t A)
    obtain ⟨b,eb⟩ := cubes (aeval t B)
    obtain ⟨c,ec⟩ := cubes (aeval t C)
    refine ⟨a+b+c,?_⟩
    rw [map_add,map_add,ea,eb,ec,e]
    dsimp [t]
    field_simp
    ring
  have le := Fintype.card_le_of_surjective i surj
  rw [card,ZMod.card] at le
  omega

/-- A triple of integer polynomials can parametrize a linear target only
when the slope is divisible by both 2 and 3. -/
theorem six_dvd {A B C : ℤ[X]} {m k : ℤ}
    (h : A^3+B^3+C^3=Polynomial.C m*X+Polynomial.C k) : (6:ℤ)∣m := by
  have even := two_dvd h
  have d := congrArg (fun p : ℤ[X] => (derivative p).eval 0) h
  simp only [derivative_add,derivative_pow,derivative_mul,derivative_C,derivative_X,
    zero_mul,zero_add,mul_one,add_zero,eval_add,eval_mul,eval_C,eval_pow] at d
  have third : (3:ℤ)∣m := ⟨(A.eval 0)^2*(derivative A).eval 0+(B.eval 0)^2*(derivative B).eval 0+(C.eval 0)^2*(derivative C).eval 0,by linear_combination -d⟩
  omega

#print axioms six_dvd
end ThreeCubesResearch.PolynomialTargetSlope
