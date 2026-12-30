import Dec30IXUpperFormula
import Dec30IXUpperMix

/-! The two weighted bounds force a width strictly below 219/100. -/
namespace ThreeCubesResearch.IX.Upper

variable {z y j x i h c d r H Δ ρ : ℝ}

theorem fine
    (hz : 0 ≤ z) (hz' : z ≤ 1/4)
    (hj : -j ≤ y)
    (hx : 0 ≤ x) (hx' : x ≤ 1/4)
    (hi : 0 ≤ i) (hi' : 9*i ≤ 2*z)
    (hD : 0 ≤ Δ) (hs : 2*y+Δ ≤ 1-z+i)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hH : H=max 0 (i*(2+z)-r))
    (hd : d ≤ (2*(2+z)+1)*x+(i+h)+(2*(i*(2+z))+c)+r)
    (hρ : 1/2 ≤ ρ) (hρ' : ρ ≤ 2/3)
    (hb : 0 ≤ total ρ z y j x i h c d r H Δ) :
    0 ≤ reduced ρ z y := by
  rw [pay_expansion] at hb
  have hpay := costs (W:=2+z) (I:=i*(2+z)) (by linarith only [hz]) hρ
    (show i ≤ 1/2 by linarith only [hi',hz']) hx hd hH
  rw [show 2+z-1=1+z by ring] at hpay
  have h1 : 2+2*i+2*y-z/2-ρ*(3*z+6) ≤ 0 := by
    linarith only [hs,hD,hz,hi',mul_le_mul_of_nonneg_right hρ
      (by linarith only [hz] : 0 ≤ 3*z+6)]
  have h2 : Δ-ρ-4*i-j+y+3*z/2-1 ≤ 0 := by
    linarith only [hs,hj,hi,hρ,hz']
  have h3 := mul_le_mul_of_nonneg_right hρ' (show 0 ≤ z+1 from by linarith only [hz])
  have h4 : 2*ρ*(z+1)-3*i-2 ≤ 0 := by linarith only [h3,hz',hi]
  have h5 : ρ*(z+1)-2*i+x-11/10 ≤ 0 := by linarith only [h3,hz',hi,hx']
  have h6 : ρ*(3*z^2+11*z+9)-x*(4*z+11)-19*z/10-39/5 ≤ 0 := by
    linarith only [hz',mul_le_mul_of_nonneg_right hρ'
      (by linarith only [hz,sq_nonneg z] : 0 ≤ 3*z^2+11*z+9),
      mul_le_mul_of_nonneg_left hz' hz,
      mul_nonneg hx (show 0 ≤ 4*z+11 by linarith only [hz])]
  have h7 : x*(z+5/2)+ρ*(2*z^2+7*z+5)-2*z-5 ≤ 0 := by
    linarith only [hz',mul_le_mul_of_nonneg_right hρ'
      (by linarith only [hz,sq_nonneg z] : 0 ≤ 2*z^2+7*z+5),
      mul_le_mul_of_nonneg_left hz' hz,
      mul_le_mul_of_nonneg_right hx' (show 0 ≤ z+5/2 by linarith only [hz])]
  linarith only [hb,hpay,mul_nonpos_of_nonneg_of_nonpos hD h1,
    mul_nonpos_of_nonneg_of_nonpos hh h2,mul_nonpos_of_nonneg_of_nonpos hc h4,
    mul_nonpos_of_nonneg_of_nonpos hr h5,mul_nonpos_of_nonneg_of_nonpos hi h6,
    mul_nonpos_of_nonneg_of_nonpos hx h7,
    mul_nonneg (sq_nonneg i) (show 0 ≤ 6*z+17 by linarith only [hz]),sq_nonneg j]

theorem upper
    (hy : 0 ≤ y) (hy' : y ≤ 1/2)
    (h0 : 0 ≤ reduced (1/2) z y) (h1 : 0 ≤ reduced (2/3) z y) :
    z < 19/100 := by
  by_contra! h
  unfold reduced at h0 h1
  have hz : 0 ≤ z := by linarith only [h]
  have h2 := mul_le_mul_of_nonneg_left h hz
  have h3 : 1/8 < y := by
    by_contra! he
    linarith only [h0,h2,h,he,mul_le_mul_of_nonneg_right he hy]
  linarith only [h1,h2,h,h3,mul_le_mul_of_nonneg_right h hy,
    mul_nonneg (sub_nonneg.mpr h3.le) (sub_nonneg.mpr hy')]

#print axioms fine
#print axioms upper

end ThreeCubesResearch.IX.Upper
