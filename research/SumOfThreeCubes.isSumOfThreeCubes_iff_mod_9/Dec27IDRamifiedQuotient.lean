import Dec27IDRamifiedDiv
import Dec27IDRamifiedTrace

/-! A second integral quotient and a cancellation for skew Eisenstein pairs. -/

namespace ThreeCubesResearch.IDRamified

variable {n D M L p k g h r e j u : ℤ}

theorem quotient (hm : M ∣ 27*n*L^3-1)
    (hg : g*L=h*M+k) (hr : r=h*L-27*k*g) (he : e=L^2-27*k*M) :
    h*e=r*L+27*k^2 ∧ M ∣ 27*n*e*L-1 ∧
    ∃ w : ℤ, h ∣ w ∧
      M*w=27*n*((r^2+27*h*k^2)*L+27*r*k^2)-h^2 := by
  obtain ⟨q,hq⟩ := hm
  have hu : h*e=r*L+27*k^2 := by
    linear_combination h*he - L*hr + 27*k*hg
  have hv : r*e+27*k^2*L=h*L^3-27*k*(r+h*L)*M := by
    linear_combination r*he + L^2*hr - 27*k*L*hg
  refine ⟨hu,⟨q-729*n*k*L,?_⟩,
    h*(h*q-729*n*k*(r+h*L)),dvd_mul_right _ _,?_⟩
  · linear_combination hq + 27*n*L*he
  · linear_combination -h^2*hq - 27*n*h*hv + 27*n*r*hu

theorem cancel (hd : k*D+p-k=h*M) (he : h*e=r*L+27*k^2)
    (hj : j=L*e+27*k^3) (hu : u=(p+k)*M*L-3*p*k^2) :
    r*L^2*M=27*k*p*M*L+j*(p-k)+3*k*L^3-81*k^3*p-27*k^3*h*M+
      k*(j*D-3*(L^3+9*u)) := by
  linear_combination -j*hd - L*M*he - h*M*hj + 27*k*hu

#print axioms quotient
#print axioms cancel

end ThreeCubesResearch.IDRamified
