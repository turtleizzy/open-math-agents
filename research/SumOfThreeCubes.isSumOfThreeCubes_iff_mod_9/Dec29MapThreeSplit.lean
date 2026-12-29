import Dec29MapThreeModel

/-! The split quadratic equation left at order two. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K] [CharP K 3]
omit [CharP K 3] in
private theorem factor_one {P : K[X]} (h : IsUnit P) (h0 : eval 0 P=1) :
    P = 1 := by
  obtain ⟨r,_,hr⟩ := Polynomial.isUnit_iff.mp h
  rw [← hr,eval_C] at h0
  rw [← hr,h0,map_one]

theorem quadratic_zero {R S : K[X]} (h : S^2-R^2*X^2+R=0) : R=0 := by
  have h3 : (3:K[X])=0 := by
    simpa using CharP.cast_eq_zero K[X] 3
  have hp : (1+R*X^2+S*X)*(1+R*X^2-S*X)=1 := by
    linear_combination -X^2*h + R*X^2*h3
  have hp' : IsUnit ((1+R*X^2+S*X)*(1+R*X^2-S*X)) := by rw [hp]; exact isUnit_one
  have iu := isUnit_of_mul_isUnit_left hp'
  have iv := isUnit_of_mul_isUnit_right hp'
  have hu := factor_one iu (by simp)
  have hv := factor_one iv (by simp)
  have hr : R*X^2=0 := by linear_combination R*X^2*h3 - hu - hv
  exact (mul_eq_zero.mp hr).resolve_right (pow_ne_zero _ X_ne_zero)

#print axioms quadratic_zero

end ThreeCubesResearch.MapThree
