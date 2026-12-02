import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! If the parameter is a cube modulo a polynomial, its constant to leading
coefficient ratio is a cube. This applies to every two-coordinate quadratic
factor of a polynomial three-cube section. -/
noncomputable section
namespace ThreeCubesResearch.PolynomialFlexNorm

open Polynomial

theorem cube_ratio {K : Type*} [Field K] {H V : K[X]} (nz : H≠0) (dvd : H∣X-V^3) :
    ∃ u : K, u^3=H.coeff 0/H.leadingCoeff := by
  let w := Algebra.norm K (AdjoinRoot.mk H V)
  let s : K := (-1)^H.natDegree
  have sq : s^2=1 := by
    dsimp [s]
    rw [pow_right_comm]
    norm_num
  have hroot : AdjoinRoot.root H=(AdjoinRoot.mk H V)^3 := by
    have h := AdjoinRoot.mk_eq_zero.mpr dvd
    simpa only [map_sub,map_pow,AdjoinRoot.mk_X,sub_eq_zero] using h
  have en := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis nz)
  rw [AdjoinRoot.minpoly_powerBasis_gen,AdjoinRoot.powerBasis_gen,
    AdjoinRoot.powerBasis_dim,coeff_mul_C,hroot,map_pow] at en
  change w^3=s*(H.coeff 0*H.leadingCoeff⁻¹) at en
  refine ⟨s*w,?_⟩
  rw [mul_pow,en,div_eq_mul_inv]
  calc
    s^3*(s*(H.coeff 0*H.leadingCoeff⁻¹))=(s^2)^2*(H.coeff 0*H.leadingCoeff⁻¹) := by ring
    _=_ := by rw [sq];ring

def quad {R : Type*} [CommRing R] (x y : R) := x^2-x*y+y^2

theorem pair_ratio {P Q R : ℚ[X]} (identity : P^3+Q^3+R^3=X) (nz : quad P Q≠0) :
    ∃ u : ℚ, u^3=(quad P Q).coeff 0/(quad P Q).leadingCoeff := by
  apply cube_ratio (V:=R) nz
  refine ⟨P+Q,?_⟩
  dsimp [quad]
  linear_combination -identity

theorem nine_not_cube (u : ℚ) : u^3≠9 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro h
  have val := congrArg (padicValRat 3) h
  rw [show (9:ℚ)=(3:ℚ)^2 by norm_num,padicValRat.pow,padicValRat.pow] at val
  have self : padicValRat 3 (3:ℚ)=1 := padicValRat.self (by decide : 1<3)
  rw [self] at val
  norm_num1 at val
  omega

#print axioms cube_ratio
#print axioms pair_ratio
#print axioms nine_not_cube
end ThreeCubesResearch.PolynomialFlexNorm
