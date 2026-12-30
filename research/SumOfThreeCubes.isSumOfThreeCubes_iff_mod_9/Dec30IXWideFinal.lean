import Mathlib

/-! Closing the real inequalities for the variable-width, full-size case. -/
namespace ThreeCubesResearch.IX.WideFinal

variable {z W r i h x Q d S T : ℝ}

noncomputable def fee (s : ℝ) := max 0 (3-s)*s/2

theorem reduce_fee (hx : 0 ≤ x) (hx' : x ≤ 3/7)
    (hh : 0 ≤ h) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    max 0 (3+x-S)*(S+x)/2+max 0 (3-x-T)*(T-x-h)/2 ≤
      fee S+fee T+2*x := by
  have h1 : max 0 (3+x-S)*(S+x)/2 ≤ fee S+2*x := by
    unfold fee
    rcases le_total (3+x-S) 0 with h|h
    · rw [max_eq_left h]
      linarith only [hx,mul_nonneg (le_max_left 0 (3-S)) hS]
    rw [max_eq_right h]
    linarith only [hx,mul_le_mul_of_nonneg_left hx' hx,
      mul_le_mul_of_nonneg_right (le_max_right 0 (3-S)) hS]
  have h2 : max 0 (3-x-T)*(T-x-h)/2 ≤ fee T := by
    unfold fee
    have hf : max 0 (3-x-T) ≤ max 0 (3-T) := by
      exact max_le_max le_rfl (by linarith only [hx])
    linarith only [mul_le_mul_of_nonneg_right hf hT,
      mul_nonneg (le_max_left 0 (3-x-T)) (add_nonneg hx hh)]
  linarith only [h1,h2]

theorem one_fee (hr : 0 ≤ r) (hr' : r ≤ 6/7)
    (hS : (1+r)*(6/5+2*r)/2 ≤ S) :
    fee S ≤ 9/4*(1-r^2) := by
  unfold fee
  have hrr : r^2 ≤ r := by
    linarith only [mul_le_mul_of_nonneg_left hr' hr,hr]
  rcases le_total (3-S) 0 with h|h
  · rw [max_eq_left h]
    linarith only [hr',hrr]
  rw [max_eq_right h]
  rcases le_total r (7/10) with h0|h0
  · have hr2 := mul_le_mul_of_nonneg_left h0 hr
    linarith only [h0,hr2,sq_nonneg (S-3/2)]
  rcases le_total r (3/4) with h1|h1
  · have hs : 11/5 ≤ S := by linarith only [hS,h0,sq_nonneg (r-7/10)]
    linarith only [hs,sq_nonneg (S-11/5),h1,mul_le_mul_of_nonneg_left h1 hr]
  have hs : 3/2*(1+r^2) ≤ S := by
    linarith only [hS,h1,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hr')]
  linarith only [hs,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]

theorem two_fees (hr : 0 ≤ r) (hr' : r ≤ 6/7)
    (hi : 0 ≤ i) (hS : (1+r)*(6/5+2*r)/2 ≤ S)
    (hT : (1+r)*(6/5+2*r)/2 ≤ T) (hs : (1+r)*(3-i) ≤ S+T) :
    fee S+fee T ≤ 9/4*(1-r^2)+3*i := by
  rcases le_total (3-S) 0 with h|h
  · have h0 : fee S = 0 := by simp [fee,max_eq_left h]
    linarith only [h0,hi,one_fee hr hr' hT]
  rcases le_total (3-T) 0 with h'|h'
  · have h0 : fee T = 0 := by simp [fee,max_eq_left h']
    linarith only [h0,hi,one_fee hr hr' hS]
  unfold fee
  rw [max_eq_right h,max_eq_right h']
  have hm : 3*r-2*i ≤ S+T-3 := by
    linarith only [hs,hi,mul_le_mul_of_nonneg_right hr' hi]
  linarith only [mul_le_mul_of_nonneg_left hm hr,hi,mul_le_mul_of_nonneg_right hr' hi,
    sq_nonneg (S-T),sq_nonneg (S+T-3-3*r)]

theorem individual (hW : W=3-z) (hz : z ≤ 1)
    (hi : 0 ≤ i) (hr : 0 ≤ r) (hr' : r ≤ 31*z/40+d/4)
    (hQ : Q ≤ 5*W/4-9/4-13*i/4-d/2)
    (hS : (1+r)*(3-i-Q)/2 ≤ S) :
    (1+r)*(6/5+2*r)/2 ≤ S := by
  have h : 6/5+2*r ≤ 3-i-Q := by linarith only [hW,hz,hi,hr',hQ]
  linarith only [hS,mul_le_mul_of_nonneg_left h (add_nonneg zero_le_one hr)]

theorem margin (hw : 2 ≤ W) (hW : W=3-z)
    (hz : 0 ≤ z) (hd : 0 ≤ d) (hd' : d ≤ 5*W/2-9/2)
    (hr : r=min (6/7) (31*z/40+d/4)) :
    9/2+W/2+2*d+9/4*(1-r^2) < W*(3*(1+r)+2*W-6) := by
  rcases le_total (6/7) (31*z/40+d/4) with h|h
  · rw [hr,min_eq_left h]
    linarith only [hw,hd',sq_nonneg (W-2)]
  rw [hr,min_eq_right h,hW]
  linarith only [hz,hd,sq_nonneg d,mul_nonneg hd hz,sq_nonneg (z-3/4)]

theorem obstruction {F H ε ε' k k' : ℝ}
    (hw : 2 ≤ W) (hW : W=3-z)
    (hz : 0 ≤ z) (hd : 0 ≤ d) (hd' : d ≤ 5*W/2-9/2)
    (hr : r=min (6/7) (31*z/40+d/4))
    (hx : 0 ≤ x) (hx' : x ≤ 3/7) (hh : 0 ≤ h) (hi : 0 ≤ i)
    (hS : (1+r)*(6/5+2*r)/2 ≤ S)
    (hT : (1+r)*(6/5+2*r)/2 ≤ T)
    (hs : (1+r)*(3-i) ≤ S+T)
    (he : ε=k+3-W-S) (he' : ε'=k'+3-W-T)
    (hbd : F+H ≤ W*(ε+ε')+9/2+W/2+2*d-2*x-14*i)
    (hlo : W*(k+k') ≤ F+H+
      max 0 (3+x-S)*(S+x)/2+max 0 (3-x-T)*(T-x-h)/2) : False := by
  have h0 : 0 ≤ r := by rw [hr]; exact le_min (by norm_num) (by positivity)
  have h1 : r ≤ 6/7 := by rw [hr]; exact min_le_left _ _
  have hp : 0 ≤ W := by linarith only [hw]
  have hlow : 0 ≤ (1+r)*(6/5+2*r)/2 := by positivity
  have h2 := reduce_fee hx hx' hh (hlow.trans hS) (hlow.trans hT)
  have h3 := two_fees h0 h1 hi hS hT hs
  have h4 := margin hw hW hz hd hd' hr
  have h5 : W*(1+r)*i ≤ 6*i := by
    have h : W*(1+r) ≤ 6 := by
      linarith only [mul_le_mul_of_nonneg_left h1 hp,hW,hz,hp]
    exact mul_le_mul_of_nonneg_right h hi
  rw [he,he'] at hbd
  linarith only [hbd,hlo,h2,h3,h4,h5,hi,mul_le_mul_of_nonneg_left hs hp]

#print axioms reduce_fee
#print axioms one_fee
#print axioms two_fees
#print axioms individual
#print axioms margin
#print axioms obstruction

end ThreeCubesResearch.IX.WideFinal
