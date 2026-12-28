import Dec27IDSecantReciprocal

/-! The two sign choices of the ordinate give a product whose leading
terms cancel. -/
namespace ThreeCubesResearch.ID.Secant

variable {d U V E F L : ℤ}

def test (d U V e : ℤ) := 2*d*e^2-9*(U+V)*(U-V)^2

theorem sum_test (h₁ : 4*U^3-d*E^2=27*L) (h₂ : 4*V^3-d*F^2=27*L) :
    test d U V (E-F)+test d U V (E+F)=4*(U+V)^3-6*(U+V)*(U-V)^2-216*L := by
  unfold test
  linear_combination -4*h₁-4*h₂

theorem product_test (h₁ : 4*U^3-d*E^2=27*L) (h₂ : 4*V^3-d*F^2=27*L) :
    test d U V (E-F)*test d U V (E+F)=
      (U-V)^2*(4*(U-V)^4-3*(U+V)^2*(U-V)^2+1944*(U+V)*L) := by
  let h := 9*(U+V)*(U-V)^2
  calc
    _ = 4*(d*E^2-d*F^2)^2-4*h*(d*E^2+d*F^2)+h^2 := by unfold test h;ring
    _ = _ := by
      rw [show d*E^2=4*U^3-27*L by linear_combination -h₁,
        show d*F^2=4*V^3-27*L by linear_combination -h₂]
      unfold h
      ring

theorem absorption {X M Y : ℤ} (hx : 4*M^4<X) (hy : 4096*M^2*Y<X^2)
    (hm : 1≤M) (hn : 0≤Y)
    (hb : 4*X^3 ≤ 2*(M^2*(4*M^4+3*X^2*M^2+1944*X*Y))+6*X*M^2+216*Y) :
    False := by
  have h₀ : 1≤M^2 := by nlinarith only [hm]
  have h₁ : M^2≤M^4 := by nlinarith only [h₀]
  have h₂ : 4<X := by omega
  have hp : 0<X := by omega
  have h₃ : 16*X*M^2≤X^3 := by
    have h : 16*M^2≤X^2 := by
      nlinarith only [mul_le_mul (show 4*M^2≤X by omega) h₂.le (by decide : (0:ℤ)≤4) hp.le]
    nlinarith only [mul_le_mul_of_nonneg_left h hp.le]
  have h₄ : 16*M^6≤X^2 := by
    nlinarith only [mul_le_mul (show 4*M^2≤X by omega) hx.le (by positivity) hp.le]
  have h₅ : 4*X^2≤X^3 := by nlinarith only [mul_le_mul_of_nonneg_left h₂.le (sq_nonneg X)]
  have h₆ : 4*X^2*M^4≤X^3 := by nlinarith only [mul_le_mul_of_nonneg_left hx.le (sq_nonneg X)]
  have h₇ : 4096*X*M^2*Y<X^3 := by nlinarith only [mul_lt_mul_of_pos_left hy hp]
  have h₈ : Y≤X*M^2*Y := le_mul_of_one_le_left hn (by nlinarith only [h₂,h₀])
  linarith only [hb,h₃,h₄,h₅,h₆,h₇,h₈,hn]

#print axioms sum_test
#print axioms product_test
#print axioms absorption

end ThreeCubesResearch.ID.Secant
