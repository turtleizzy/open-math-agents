import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The Cartier coefficient test at 37 for the degree-six curve
2 v³ = 114 - (c + a t²)³. Its use in the specialization argument is
described in quadratic_third_coordinate.md. -/

namespace ThreeCubesResearch.QuadraticThird37

open Polynomial

abbrev F := ZMod 37

/-- The branch polynomial in the variable U = a t². -/
noncomputable def branch (c : F) : F[X] := C 20 + C (-19) * (X + C c)^3

private def coefficient (c : F) (m h : ℕ) : F :=
  ∑ j ∈ Finset.range (m+1), ((-19 : F)^j * 20^(m-j)) *
    (Nat.fast_choose m j : F) * c^(3*j-h) * (Nat.fast_choose (3*j) h : F)

theorem coeff_formula (c : F) (m h : ℕ) :
    ((branch c)^m).coeff h = coefficient c m h := by
  unfold branch coefficient
  rw [add_comm,add_pow,←lcoeff_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [lcoeff_apply,mul_pow,←C_pow,←C_eq_natCast,coeff_mul_C,
    coeff_C_mul,←pow_mul,coeff_X_add_C_pow,Nat.choose_eq_fast_choose]
  ring

private def determinant (c s : F) : F :=
  let h := coefficient c
  let l : F := -10
  (l-s*h 12 18)*(l-h 24 36)*
    (l^2-s*(h 24 18+h 24 54)*l+h 24 18*h 24 54-h 24 17*h 24 55)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 6000000 in
private theorem without_root :
    ∀ c : F, determinant c 1≠0 ∧ determinant c (-1)≠0 := by decide +kernel

theorem cartier_no_eigenvalue (c s : F) (hs : s=1 ∨ s= -1) :
    let h := fun m h : ℕ => ((branch c)^m).coeff h
    let l : F := -10
    (l-s*h 12 18)*(l-h 24 36)*
      (l^2-s*(h 24 18+h 24 54)*l+h 24 18*h 24 54-h 24 17*h 24 55) ≠ 0 := by
  dsimp only
  simp only [coeff_formula]
  rcases hs with rfl|rfl
  · exact (without_root c).1
  · exact (without_root c).2

theorem noncube : ∀ c : F, c^3≠114 := by decide +kernel

theorem node {K : Type*} [CommRing K] {u v h : K} (hv : v^2=u*(u-h)) :
    (2*u-h+2*v)*(2*u-h-2*v)=h^2 := by linear_combination -4*hv

end ThreeCubesResearch.QuadraticThird37
