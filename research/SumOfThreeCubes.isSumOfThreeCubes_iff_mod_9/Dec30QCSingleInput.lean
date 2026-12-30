import Dec30QCSingleCube
import Dec30QCSingleThree

/-! Input data and the fifth-power congruence forced by the determinant. -/
namespace ThreeCubesResearch.QC

namespace Center

structure Seed (n p b c d t v : ℤ) : Prop where
  bp : b ≠ 0
  cp : 0 < c
  dp : 0 < d
  bc : IsCoprime b c
  pd : IsCoprime p d
  pb : IsCoprime p b
  pc : IsCoprime p c
  input : p*v=b^3-n*c^3
  level : 2*p^2+9*b*c*t=d^3*v

def pivot (p b c d t : ℤ) := p^4+3*p^2*b*c*t-3*(b*c*t)^2-p*b^3*d^3
def target (n p b c : ℤ) := 3*p*n*(b^3+n*c^3)
def det3 (n p b c d t v : ℤ) := J n p b c d (3*t) v
def shift (n p b c t v : ℤ) := 9*p*n*c^2-9*b*t*v

variable {n p b c d t v w y u : ℤ}

theorem Data.seed (hi : Data n p b c d (3*t) v w y u) : Seed n p b c d t v :=
  ⟨hi.bp,hi.cp,hi.dp,hi.bc,hi.pd,hi.pb,hi.pc,hi.input,by linear_combination hi.level⟩

namespace Seed

theorem d3 (hi : Seed n p b c d t v) : IsCoprime d 3 := by
  apply IsCoprime.symm
  apply Int.prime_three.coprime_iff_not_dvd.mpr
  intro he
  have hp := hi.pd.symm.of_isCoprime_of_dvd_left he
  have h : (3:ℤ) ∣ 2 := by
    apply (show IsCoprime 3 (p^2) from hp.pow_right).dvd_of_dvd_mul_right
    rw [show 2*p^2=d^3*v-3*(3*b*c*t) by linear_combination hi.level]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_pow he (by decide : 3 ≠ 0)) _) (dvd_mul_right _ _)
  norm_num at h

theorem pivot_unit (hi : Seed n p b c d t v) : IsCoprime b (c*pivot p b c d t) := by
  apply hi.bc.mul_right
  obtain ⟨a,m,h⟩ := (show IsCoprime b (p^4) from hi.pb.symm.pow_right)
  refine ⟨a-m*(3*p^2*c*t-3*b*c^2*t^2-p*b^2*d^3),m,?_⟩
  unfold pivot
  linear_combination h

set_option maxHeartbeats 480000

theorem det_form (hi : Seed n p b c d t v) :
    p*det3 n p b c d t v=3*n*c*pivot p b c d t+9*b^5*t^2 := by
  unfold det3 J pivot
  linear_combination -3*n*c*p^2*hi.level+(9*b^2*t^2-3*n*c*p*d^3)*hi.input

theorem remainder (hf : Free n) (hi : Seed n p b c d t v)
    (hw : det3 n p b c d t v*w=target n p b c) :
    b^3 ∣ c*pivot p b c d t*w-p^2*n*c^3 := by
  have h₀ : b^5 ∣ n*(c*pivot p b c d t*w-p^2*(b^3+n*c^3)) := by
    refine ⟨-3*t^2*w,?_⟩
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    unfold target at hw
    linear_combination p*hw-w*hi.det_form
  obtain ⟨a,ha⟩ := hf.cancel hi.bp h₀
  exact ⟨a+p^2,by linear_combination ha⟩

#print axioms d3
#print axioms pivot_unit
#print axioms det_form
#print axioms remainder

end Seed

end Center

end ThreeCubesResearch.QC
