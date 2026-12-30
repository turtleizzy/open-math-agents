import Dec30QCRatData

/-! A positive definite sextic controls every extra denominator in the input sum. -/
namespace ThreeCubesResearch.QC

namespace Center

def theta (b c n : ℤ) := 8*b^6+11*n*b^3*c^3+8*n^2*c^6

namespace Data

variable {n p b c d k v w y u : ℤ}

theorem first (hi : Data n p b c d k v w y u) :
    d ∣ 2*b^3+4*n*c^3+3*b^2*c*u := by
  apply hi.pd.symm.dvd_of_dvd_mul_left
  refine ⟨d^2*v*(3*p*c*w+v)-9*b^3*c*y,?_⟩
  linear_combination 3*c*hi.pair+3*p*c*hi.third-2*p*hi.input+(3*p*c*w+v)*hi.level

private def tail (n p c d v : ℤ) :=
  d^3*v^3-4*p^2*v^2-18*p*n*c^3*v-27*n^2*c^6

set_option maxHeartbeats 490000

private theorem congruence (hi : Data n p b c d k v w y u) :
    9*c^2*J n p b c d k v = p^3*(4*b^3+5*n*c^3)+d^3*tail n p c d v := by
  unfold J tail
  linear_combination ((3*b*c*k+d^3*v-2*p^2)*v-18*p*n*c^3)*hi.level+4*p^3*hi.input

theorem second_strong (hi : Data n p b c d k v w y u) :
    d^3 ∣ 3*((5*b^3+4*n*c^3)*(n*c^3)+(4*b^3+5*n*c^3)*(b^2*c*u)) := by
  apply hi.pd.symm.pow_left.dvd_of_dvd_mul_left
  refine ⟨c*w*(tail n p c d v-p*v*(4*b^3+5*n*c^3)),?_⟩
  linear_combination -9*c^3*hi.weight+c*w*hi.congruence+
    p*c*(4*b^3+5*n*c^3)*(3*hi.third-w*hi.level)

theorem second (hi : Data n p b c d k v w y u) :
    d ∣ 3*((5*b^3+4*n*c^3)*(n*c^3)+(4*b^3+5*n*c^3)*(b^2*c*u)) := by
  exact dvd_trans (dvd_pow (dvd_refl d) (by decide : 3 ≠ 0)) hi.second_strong

theorem denominator (hi : Data n p b c d k v w y u) : d ∣ theta b c n := by
  have h := dvd_sub (dvd_mul_of_dvd_right hi.first (4*b^3+5*n*c^3)) hi.second
  rw [show theta b c n=(4*b^3+5*n*c^3)*(2*b^3+4*n*c^3+3*b^2*c*u)-
     3*((5*b^3+4*n*c^3)*(n*c^3)+(4*b^3+5*n*c^3)*(b^2*c*u)) by unfold theta;ring]
  exact h

theorem theta_pos (hi : Data n p b c d k v w y u) : 0 < theta b c n := by
  have h : 32*theta b c n=(16*n*c^3+11*b^3)^2+135*(b^3)^2 := by
    unfold theta
    ring
  nlinarith [sq_nonneg (16*n*c^3+11*b^3),sq_pos_of_ne_zero (pow_ne_zero 3 hi.bp)]

#print axioms first
#print axioms second_strong
#print axioms denominator
#print axioms theta_pos

end Data

end Center

end ThreeCubesResearch.QC
