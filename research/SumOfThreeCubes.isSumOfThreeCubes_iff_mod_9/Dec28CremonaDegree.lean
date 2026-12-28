import PolynomialLinearPair
import PolynomialSectionNorm

/-! The tangent-line deficit and a multiplicity estimate for rational polynomial sections. -/
namespace ThreeCubesResearch.Cremona

open Polynomial

private theorem quad_degree {f g : ℚ[X]} (hf : f ≠ 0)
    (deg : g.natDegree = f.natDegree) :
    (f^2-f*g+g^2).natDegree = 2*f.natDegree := by
  have dg : g.natDegree ≤ f.natDegree := deg.le
  have bd : (f^2-f*g+g^2).natDegree ≤ 2*f.natDegree := by
    apply natDegree_add_le_of_degree_le
    · apply (natDegree_sub_le ..).trans
      apply max_le
      · exact natDegree_pow_le
      · exact natDegree_mul_le.trans (by omega)
    · rw [natDegree_pow, deg]
  apply natDegree_eq_of_le_of_coeff_ne_zero bd
  rw [coeff_add,coeff_sub,coeff_pow_of_natDegree_le le_rfl,
    coeff_pow_of_natDegree_le dg,two_mul,coeff_mul_add_eq_of_natDegree_le le_rfl dg,
    coeff_natDegree]
  have h := sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hf)
  nlinarith [sq_nonneg (f.leadingCoeff - g.coeff f.natDegree)]

theorem deficit {f g h : ℚ[X]} (id : f^3 + g^3 + h^3 = X)
    (deg : g.natDegree = f.natDegree) (lt : h.natDegree < f.natDegree) :
    2 ≤ (f+g).natDegree ∧
      f.natDegree = 3*(f.natDegree - h.natDegree) + (f+g).natDegree := by
  have nz : f ≠ 0 := fun q => by simp [q] at lt
  have L : f+g ≠ 0 := by
    intro z
    have e : h^3 = X := by linear_combination id - (f^2-f*g+g^2)*z
    have d := congrArg natDegree e
    rw [natDegree_pow,natDegree_X] at d
    omega
  have d := quad_degree nz deg
  have nq : f^2-f*g+g^2 ≠ 0 := by
    intro z
    rw [z,natDegree_zero] at d
    omega
  have sum : h^3 + (f+g)*(f^2-f*g+g^2) = X := by linear_combination id
  have dp : ((f+g)*(f^2-f*g+g^2)).natDegree = (f+g).natDegree+2*f.natDegree := by
    rw [natDegree_mul L nq,d]
  have dh := natDegree_pow (n:=3) h
  have eq : (h^3).natDegree = ((f+g)*(f^2-f*g+g^2)).natDegree := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with a|b
    · have e := natDegree_add_eq_right_of_natDegree_lt a
      rw [sum,natDegree_X] at e
      omega
    · have e := natDegree_add_eq_left_of_natDegree_lt b
      rw [sum,natDegree_X] at e
      omega
  have nz₀ : (f+g).natDegree ≠ 0 := by
    intro z
    have e := congrArg (eval 0) id
    simp only [eval_add, eval_pow, eval_X,(PolynomialSectionNorm.common_zero id deg lt).1] at e
    have s : (f+g).eval 0 = 0 := by
      rw [eval_add, ← eq_neg_iff_add_eq_zero]
      apply (show Odd 3 by decide).pow_injective
      linear_combination e
    apply L
    rw [eq_C_of_natDegree_eq_zero z, coeff_zero_eq_eval_zero, s, C_0]
  have nb := PolynomialLinearPair.pair_degree_ne_one id deg lt
  omega

end ThreeCubesResearch.Cremona
