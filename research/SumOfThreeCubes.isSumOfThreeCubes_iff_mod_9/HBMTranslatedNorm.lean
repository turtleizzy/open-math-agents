import PrimeDenominatorForms
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree

/-! Cubic norm realization of the binary forms used in Heath-Brown and
Moroz (2004), equation (1.1). Clearing the leading coefficient produces
two algebraic integers and their norm is an explicit multiple of the form. -/
namespace ThreeCubesResearch.HBMTranslatedNorm
open Algebra Polynomial PrimeDenominatorForms

theorem norm_sub_generator {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (pb : PowerBasis K S) (t : K) :
    norm K (algebraMap K S t-pb.gen)=(minpoly K pb.gen).eval t := by
  rw [norm_eq_matrix_det pb.basis,map_sub,AlgHom.commutes,←charpoly_leftMulMatrix pb,
    Matrix.eval_charpoly]
  rfl

variable (a b c d : ℤ)
local notation "P" => polynomial a b c d
local notation "K" => AdjoinRoot P
local notation "θ" => AdjoinRoot.root P

private theorem degree (ha : a≠0) : (P).natDegree=3 := by
  have h : (a:ℚ)≠0 := by exact_mod_cast ha
  unfold polynomial
  compute_degree!

private theorem leading (ha : a≠0) : (P).leadingCoeff=(a:ℚ) := by
  change (P).coeff (P).natDegree=_
  rw [degree a b c d ha]
  simp only [polynomial,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
  norm_num

theorem finrank_three (ha : a≠0) : Module.finrank ℚ K=3 := by
  have hd := degree a b c d ha
  have hn : P≠0 := by rintro e; simp [e] at hd
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis hn).basis,Fintype.card_fin]
  exact hd

theorem norm_binary (ha : a≠0) (x y : ℚ) :
    norm ℚ (algebraMap ℚ K x-algebraMap ℚ K y*θ) =
      ((a:ℚ)*x^3+(b:ℚ)*x^2*y+(c:ℚ)*x*y^2+(d:ℚ)*y^3)/(a:ℚ) := by
  have hd := degree a b c d ha
  have hn : P≠0 := by rintro e; simp [e] at hd
  have haQ : (a:ℚ)≠0 := by exact_mod_cast ha
  let pb := AdjoinRoot.powerBasis hn
  have dn (q : ℚ) : norm ℚ (algebraMap ℚ K q)=q^3 := by
    rw [norm_algebraMap_of_basis pb.basis,Fintype.card_fin]
    change q^(P).natDegree=q^3
    rw [hd]
  by_cases hy : y=0
  · rw [hy,map_zero,zero_mul,sub_zero,dn]
    field_simp [haQ]
    ring
  · have fact : algebraMap ℚ K x-algebraMap ℚ K y*θ=
        algebraMap ℚ K y*(algebraMap ℚ K (x/y)-θ) := by
      rw [mul_sub,←map_mul,show y*(x/y)=x by field_simp [hy]]
    rw [fact,map_mul,dn]
    change _*norm ℚ (algebraMap ℚ K (x/y)-pb.gen)=_
    rw [norm_sub_generator,AdjoinRoot.minpoly_powerBasis_gen hn,leading a b c d ha]
    simp [polynomial]
    field_simp [haQ,hy]

/-- A scaled root of the possibly nonmonic defining polynomial is an algebraic integer. -/
theorem scaled_root_integral : IsIntegral ℤ ((a:K)*θ) := by
  let f : ℤ[X] := X^3+C b*X^2+C (a*c)*X+C (a^2*d)
  have monic : f.Monic := by dsimp [f]; monicity!
  refine ⟨f,monic,?_⟩
  have e : aeval θ P=0 := by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  change aeval ((a:K)*θ) f=0
  change aeval θ (C (a:ℚ)*X^3+C (b:ℚ)*X^2+C (c:ℚ)*X+C (d:ℚ))=0 at e
  simp only [map_add,map_mul,map_pow,aeval_C,aeval_X,map_intCast] at e
  simp only [f,map_add,map_mul,map_pow,aeval_C,aeval_X]
  push_cast at e ⊢
  change ((a:K)*θ)^3+(b:K)*((a:K)*θ)^2+(a:K)*(c:K)*((a:K)*θ)+(a:K)^2*(d:K)=0
  linear_combination (a:K)^2*e

theorem integral_norm_form (ha : a≠0) (x y : ℤ) :
    norm ℚ ((a:K)*(x:K)-(y:K)*((a:K)*θ)) =
      (a:ℚ)^2*(form a b c d x y:ℚ) := by
  have e := norm_binary a b c d ha (x:ℚ) (y:ℚ)
  have hn : P≠0 := by intro he; have d := degree a b c d ha; simp [he] at d
  have haQ : (a:ℚ)≠0 := by exact_mod_cast ha
  have dn : norm ℚ (a:K)=(a:ℚ)^3 := by
    have aa : (a:K)=algebraMap ℚ K (a:ℚ) := (map_intCast ..).symm
    rw [aa,norm_algebraMap_of_basis (AdjoinRoot.powerBasis hn).basis,Fintype.card_fin]
    change _=(a:ℚ)^3
    rw [AdjoinRoot.powerBasis_dim,degree a b c d ha]
  rw [show (a:K)*(x:K)-(y:K)*((a:K)*θ)=(a:K)*((x:K)-(y:K)*θ) by ring,map_mul,dn]
  simp only [map_intCast] at e
  rw [e]
  push_cast [form]
  field_simp [haQ]

#print axioms scaled_root_integral
#print axioms integral_norm_form
end ThreeCubesResearch.HBMTranslatedNorm
