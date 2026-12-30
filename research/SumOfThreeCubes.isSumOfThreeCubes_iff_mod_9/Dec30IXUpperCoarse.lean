import Dec30IXUpperFormula

/-! The first width reduction. -/
namespace ThreeCubesResearch.IX.Upper

variable {z y j x i h c d r H Δ : ℝ}

theorem coarse
    (hz : 0 ≤ z)
    (hj : -j ≤ y)
    (hx : 0 ≤ x) (hi : 0 ≤ i) (hi' : 9*i ≤ 2*z)
    (hD : 0 ≤ Δ) (hs : 2*y+Δ ≤ 1-z+i)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hr : 0 ≤ r) (hH : 0 ≤ H)
    (hd : 0 ≤ d) (hd' : d ≤ 3/2)
    (hb : 0 ≤ total (1/2) z y j x i h c d r H Δ) :
    0 ≤ 3/2-15*z/2-3*z^2+2*y^2+(2+z)*d-17*i/2-11*x := by
  rw [half_expansion] at hb
  have h1 : 2*i+2*y-2*z-1 ≤ 0 := by linarith only [hi',hs,hD,hz]
  have h2 : Δ-i-j+y-x+z/2-7/2 ≤ 0 := by linarith only [hs,hj,hx,hz]
  have h3 : 2*i-z/2-5/2 ≤ 0 := by linarith only [hi',hz]
  have h4 : 3*i-z-5 ≤ 0 := by linarith only [hi',hz]
  linarith only [hb,mul_nonpos_of_nonneg_of_nonpos hD h1,
    mul_nonpos_of_nonneg_of_nonpos hh h2,mul_nonpos_of_nonneg_of_nonpos hH h3,
    mul_nonpos_of_nonneg_of_nonpos hr h4,
    mul_nonneg hc (add_nonneg hx (by norm_num : (0:ℝ) ≤ 3)),
    mul_nonneg hd hi,mul_le_mul_of_nonneg_right hd' hx,
    mul_nonneg (sq_nonneg i) (show 0 ≤ 2*z+6 by linarith only [hz]),
    mul_nonneg hi hx,mul_nonneg hi hz,sq_nonneg j,
    mul_nonneg (sq_nonneg x) (show 0 ≤ z+5/2 by linarith only [hz]),
    mul_nonneg hx (show 0 ≤ z^2+15*z/2 by linarith only [hz,sq_nonneg z])]

theorem quarter
    (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hx : 0 ≤ x) (hi : 0 ≤ i)
    (hs : 2*y ≤ 1-z+i)
    (hd : y+3*d-5*i-3*x*(2+z)/2 ≤ 2*z)
    (hb : 0 ≤ 3/2-15*z/2-3*z^2+2*y^2+(2+z)*d-17*i/2-11*x) :
    z < 1/4 := by
  by_contra! h
  have h1 : (2+z)^2 ≤ 9 := by
    linarith only [mul_self_le_mul_self (by linarith : 0 ≤ 2+z)
      (by linarith : 2+z ≤ 3)]
  have h2 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2+z by linarith only [hz])
  have h3 := mul_le_mul_of_nonneg_left hs hy
  linarith only [hb,h,h2,h3,mul_le_mul_of_nonneg_left h1 hx,
    mul_le_mul_of_nonneg_left hy' hi,mul_le_mul_of_nonneg_right h hy,
    mul_le_mul_of_nonneg_left hz' hi,mul_le_mul_of_nonneg_left h hz,hi,hx]

#print axioms coarse
#print axioms quarter

end ThreeCubesResearch.IX.Upper
