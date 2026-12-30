import Dec30QCSingleInput

/-! The input numerator powers in both coordinates cancel automatically. -/
namespace ThreeCubesResearch.QC

namespace Center

def U (n p b c t w : ℤ) := n*c^2-(p^2+3*b*c*t)*w
def Y (n p b c t v w : ℤ) := p*(p^2+4*b*c*t)*w-p*n*c^2+b*t*v

namespace Seed

variable {n p b c d t v w : ℤ}

theorem third (hf : Free n) (hi : Seed n p b c d t v)
    (hw : det3 n p b c d t v*w=target n p b c) :
    b^2 ∣ U n p b c t w := by
  obtain ⟨a,ha⟩ := hi.remainder hf hw
  apply hi.pivot_unit.pow_left.dvd_of_dvd_mul_left
  refine ⟨-(p^2+3*b*c*t)*b*a-n*c^3*(3*c^2*t^2+p*b*d^3),?_⟩
  unfold pivot at ha ⊢
  unfold U
  linear_combination -(p^2+3*b*c*t)*ha

set_option maxHeartbeats 480000

theorem pair (hf : Free n) (hi : Seed n p b c d t v)
    (hw : det3 n p b c d t v*w=target n p b c) :
    b^3 ∣ Y n p b c t v w := by
  obtain ⟨a,ha⟩ := hi.remainder hf hw
  apply (hi.pb.symm.mul_right hi.pivot_unit).pow_left.dvd_of_dvd_mul_left
  refine ⟨p^2*(p^2+4*b*c*t)*a+n*c^3*(3*c^3*t^3+p*d^3*(p^2+b*c*t))+
    c*pivot p b c d t*b*t,?_⟩
  unfold pivot at ha ⊢
  unfold Y
  linear_combination p^2*(p^2+4*b*c*t)*ha+
    c*(p^4+3*p^2*b*c*t-3*(b*c*t)^2-p*b^3*d^3)*b*t*hi.input

theorem nine (hi : Seed n p b c d t v) (w : ℤ) :
    9*Y n p b c t v w=p^3*w-shift n p b c t v+4*d^3*(p*v*w) := by
  unfold Y shift
  linear_combination 4*p*w*hi.level

#print axioms third
#print axioms pair
#print axioms nine

end Seed

end Center

end ThreeCubesResearch.QC
