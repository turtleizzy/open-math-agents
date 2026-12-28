import Dec27GEFractional

/-! A sixth-power divisibility in the small-root region. -/

namespace ThreeCubesResearch.Dec27GE.Fractional

def U (n e : ℤ) := e^10-21*n*e^7-105*n^2*e^4-35*n^3*e
def V (n e : ℤ) := 35*n*e^6+42*n^2*e^3+3*n^3

theorem conjugate (n e : ℤ) :
    e*U n e^2-4*n*V n e^2=(e^3-36*n)*(e^3-n)^6 := by
  unfold U V
  ring

theorem small_form (n e c : ℤ) :
    1728*(U n e-c*V n e) =
      27*(c+2*e)^6*(e-3*c)*e^3+
      27*(e*c^2-4*n)*(3*c^5*e^2+35*c^4*e^3+168*c^3*e^4+12*c^3*e*n+
       420*c^2*e^5+140*c^2*e^2*n+560*c*e^6+672*c*e^3*n+48*c*n^2+
       336*e^7+1680*e^4*n+560*e*n^2) := by
  unfold U V
  ring

theorem small_divisor (e c n B D : ℤ)
    (hc : B ∣ c+2*e) (hn : 27*(e*c^2-4*n)=D*B^6) :
    B^6 ∣ 1728*(U n e-c*V n e) := by
  rw [small_form,hn]
  apply dvd_add
  · exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hc 6) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem apply_small (A B C l c n : ℤ)
    (hc : 3*c=B*l+2*C*A^2) (hn : 108*n=C^3*B^6+27*c^2*(4*c-3*C*A^2)) :
    let e := 4*c-3*C*A^2
    B^6 ∣ 1728*(U n e-c*V n e) := by
  dsimp only
  apply small_divisor _ _ _ _ (-C^3)
  · refine ⟨3*l,?_⟩
    linear_combination 3*hc
  · linear_combination -hn

end ThreeCubesResearch.Dec27GE.Fractional

#print axioms ThreeCubesResearch.Dec27GE.Fractional.conjugate
#print axioms ThreeCubesResearch.Dec27GE.Fractional.small_form
#print axioms ThreeCubesResearch.Dec27GE.Fractional.small_divisor
#print axioms ThreeCubesResearch.Dec27GE.Fractional.apply_small
