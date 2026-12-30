import Dec30QCSinglePair
import Dec30QCRatDen

/-! The transfer identity from the output numerator to the sextic denominator. -/
namespace ThreeCubesResearch.QC

namespace Center

def tailJ (n p c d v : ℤ) :=
  d^3*v^3-4*p^2*v^2-18*p*n*c^3*v-27*n^2*c^6

def residueJ (n p b c d v : ℤ) :=
  27*(b*c)^3*n*(p*(7*b^3+2*n*c^3)-d^3*v^2)+v^3*(d^6*v^2-6*d^3*p^2*v+12*p^4)

namespace Seed

variable {n p b c d t v w : ℤ}

set_option maxHeartbeats 490000

theorem det_expand (hi : Seed n p b c d t v) :
    9*c^2*det3 n p b c d t v=p^3*(4*b^3+5*n*c^3)+d^3*tailJ n p c d v := by
  unfold det3 J tailJ
  linear_combination ((9*b*c*t+d^3*v-2*p^2)*v-18*p*n*c^3)*hi.level+4*p^3*hi.input

theorem pair_expand (hi : Seed n p b c d t v) (w : ℤ) :
    9*c*Y n p b c t v w=p*c*(p^2+4*d^3*v)*w-(p*(2*b^3+7*n*c^3)-d^3*v^2) := by
  unfold Y
  linear_combination -2*p*hi.input+(4*p*c*w+v)*hi.level

set_option maxHeartbeats 820000

theorem transfer (hi : Seed n p b c d t v)
    (hw : det3 n p b c d t v*w=target n p b c) :
    81*c^3*det3 n p b c d t v*Y n p b c t v w+p^4*theta b c n=
      d^3*residueJ n p b c d v := by
  have hj := hi.det_expand
  unfold target at hw
  unfold tailJ at hj
  unfold residueJ theta
  linear_combination 9*c^2*det3 n p b c d t v*hi.pair_expand w+
    9*p*c^3*(p^2+4*d^3*v)*hw-(p*(2*b^3+7*n*c^3)-d^3*v^2)*hj+
    d^3*(189*b^3*n*c^3*p+189*n^2*c^6*p-27*n*c^3*d^3*v^2+
      45*n*c^3*p^2*v+2*d^3*p*v^3-12*p^3*v^2)*hi.input

#print axioms det_expand
#print axioms pair_expand
#print axioms transfer

end Seed

end Center

end ThreeCubesResearch.QC
