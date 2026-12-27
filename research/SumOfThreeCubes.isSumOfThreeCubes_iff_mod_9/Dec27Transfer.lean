import Dec27TransferAll
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Congruent factors and the exact remaining error for three signed cubes. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

open SumOfThreeCubes

variable {n s Y X Z d m : ℤ}

theorem defect (hs : s=1 ∨ s= -1) (he : Y^3-s*n=d*(X^2-X*Z+Z^2)) :
    n - ((s*Y)^3+(-s*X)^3+(-s*Z)^3) = s*(X+Z-d)*(X^2-X*Z+Z^2) := by
  rcases hs with rfl|rfl
  · linear_combination -he
  · linear_combination he

theorem product_congruence (hs : s=1 ∨ s= -1) (he : Y^3-s*n=d*(X^2-X*Z+Z^2))
    (hm : X+Z ≡ d [ZMOD m]) :
    (s*Y)^3+(-s*X)^3+(-s*Z)^3 ≡ n [ZMOD m*(X^2-X*Z+Z^2)] := by
  rw [Int.modEq_iff_dvd,defect hs he]
  exact mul_dvd_mul (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hm.symm) s) (dvd_refl _)

theorem small_defect (hs : s=1 ∨ s= -1) (he : Y^3-s*n=d*(X^2-X*Z+Z^2))
    (hm : X+Z ≡ d [ZMOD m]) (h : |X+Z-d| < m) : IsSumOfThreeCubes n := by
  have h0 : X+Z-d=0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp hm.symm) (by
      have e := h.trans_le (le_abs_self _)
      have f : ((X+Z-d).natAbs:ℤ)<(m.natAbs:ℤ) := by simpa using e
      exact_mod_cast f)
  have hh := defect hs he
  rw [h0,mul_zero,zero_mul] at hh
  exact ⟨s*Y,-s*X,-s*Z,sub_eq_zero.mp hh⟩

private theorem table9 : ∀ x y z : ZMod 9, ¬(x^3+y^3+z^3=4 ∨ x^3+y^3+z^3=5) :=
  by decide +kernel

/-- A modular relaxation with an exact norm factor, a fixed positive
cofactor, arbitrarily large bases, and large split prime support. -/
theorem congruentFactors_iff_mod_9 : ∀ n : ℤ,
    CongruentFactors n ↔ ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  intro n
  refine ⟨?_,congruent_factors⟩
  rintro ⟨s,hs,h⟩
  obtain ⟨d,_,w⟩ := h 0 9 (by decide)
  obtain ⟨Y,X,Z,_,he,hm,_⟩ := w 0
  have h9 := (product_congruence hs he hm).of_mul_right (X^2-X*Z+Z^2)
  intro bad
  apply table9 (↑(s*Y)) (↑(-s*X)) (↑(-s*Z))
  rcases bad with ha|ha
  · left
    simpa using (ZMod.intCast_eq_intCast_iff _ _ 9).mpr (h9.trans ha)
  · right
    simpa using (ZMod.intCast_eq_intCast_iff _ _ 9).mpr (h9.trans ha)

#print axioms congruentFactors_iff_mod_9
#print axioms product_congruence
#print axioms small_defect

end ThreeCubesResearch.ResidualTransfer
