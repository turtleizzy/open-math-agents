import Mathlib

/-! Charging the slope gains for a positive displacement. -/
namespace ThreeCubesResearch.IX.LossMove

variable {s t S T U V X Y W d p x i h j j' a b A u v M N r C G P σ τ α β : ℝ}

/-- The two internal gains at weight two. -/
theorem gains
    (ha : a=(3-x)/2) (hb : b=(3+x)/2)
    (hu : u=p-j) (hv : v=p+j) (hs : s=(3-i)/2+j) (ht : t=(3-i)/2-j)
    (hs' : 3/4 ≤ s) (ht' : 3/4 ≤ t)
    (hx : 0 ≤ x) (hi : 0 ≤ i) (hh : i ≤ h) (hh' : h ≤ 2*i)
    (hM : W-d ≤ M) (hN : N=M+x+h) (hp : 1 ≤ W-d-p)
    (hr : 0 ≤ r) (hC : C=min (3/2) (1+3*r/4))
    (hS : (1+r)*s ≤ S) (hT : (1+r)*t ≤ T)
    (hU : U=b+v-i) (hV : V=a-h+u)
    (hX : min (N+S) (2*b+v)-h ≤ X)
    (hY : min (M+T) (2*a-h+u-i) ≤ Y) :
    C-i ≤ X-U ∧ C-x/2-i ≤ Y-V := by
  have h1 : C ≤ 3/2 := hC.trans_le (min_le_left _ _)
  have h2 : C ≤ 1+3*r/4 := hC.trans_le (min_le_right _ _)
  have h3 := mul_le_mul_of_nonneg_left hs' hr
  have h4 := mul_le_mul_of_nonneg_left ht' hr
  constructor
  · rcases le_total (N+S) (2*b+v) with hz|hz
    · rw [min_eq_left hz] at hX
      linarith only [h2,h3,hX,hU,hb,hv,hs,hS,hM,hN,hp,hx,hi]
    rw [min_eq_right hz] at hX
    linarith only [h1,hX,hU,hb,hx,hh']
  rcases le_total (M+T) (2*a-h+u-i) with hz|hz
  · rw [min_eq_left hz] at hY
    linarith only [h2,h4,hY,hV,ha,hu,ht,hT,hM,hp,hx,hi,hh]
  rw [min_eq_right hz] at hY
  linarith only [h1,hY,hV,ha]

/-- At most one of the two slopes can be truncated strictly. -/
theorem slopes
    (ha : a=(3-x)/2) (hb : b=(3+x)/2)
    (hs : s=(3-i)/2+j) (ht : t=(3-i)/2-j)
    (hs' : 0 ≤ s) (ht' : 0 ≤ t) (hsb : s ≤ 2*b) (hta : t ≤ 2*a)
    (hx : 0 ≤ x) (hi : 0 ≤ i) (hj : j'=|j|)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hσ : σ=min (r*s) (2*b-s))
    (hτ : τ=min (r*t) (2*a-t)) :
    0 ≤ σ ∧ 0 ≤ τ ∧ σ ≤ b ∧ τ ≤ a ∧ σ+τ ≥ r*(s+t)-2*j'-x := by
  have h1 : σ ≤ r*s := hσ.trans_le (min_le_left _ _)
  have h2 : σ ≤ 2*b-s := hσ.trans_le (min_le_right _ _)
  have h3 : τ ≤ r*t := hτ.trans_le (min_le_left _ _)
  have h4 : τ ≤ 2*a-t := hτ.trans_le (min_le_right _ _)
  have h5 := mul_le_mul_of_nonneg_right hr' hs'
  have h6 := mul_le_mul_of_nonneg_right hr' ht'
  obtain ⟨hj1,hj2⟩ := abs_le.mp hj.ge
  refine ⟨?_,?_,by linarith only [h1,h2,h5],by linarith only [h3,h4,h6],?_⟩
  · rw [hσ]; exact le_min (mul_nonneg hr hs') (sub_nonneg.mpr hsb)
  · rw [hτ]; exact le_min (mul_nonneg hr ht') (sub_nonneg.mpr hta)
  rw [hσ,hτ]
  rcases le_total (r*s) (2*b-s) with he|he <;>
    rcases le_total (r*t) (2*a-t) with hf|hf
  · rw [min_eq_left he,min_eq_left hf]; linarith only [hj1,hj2,hx]
  · rw [min_eq_left he,min_eq_right hf]; linarith only [h6,ha,ht,hi,hj1]
  · rw [min_eq_right he,min_eq_left hf]; linarith only [h5,hb,hs,hi,hj2,hx]
  rw [min_eq_right he,min_eq_right hf]
  linarith only [ha,hb,hs,ht,hi,hx,h5,h6,hj1,hj2]

theorem movement
    (ha : a=(3-x)/2) (hb : b=(3+x)/2) (hwb : b ≤ W) (hwA : A ≤ W)
    (hS : (1+r)*s ≤ S) (hT : (1+r)*t ≤ T)
    (hU : C-i ≤ X-U) (hV : C-x/2-i ≤ Y-V)
    (hx : 0 ≤ x) (hi : 0 ≤ i) (hj : 0 ≤ j')
    (hC : 0 ≤ C) (hC' : C ≤ 3/2)
    (hσ : σ=min (r*s) (2*b-s)) (hτ : τ=min (r*t) (2*a-t))
    (hσ' : 0 ≤ σ) (hτ' : 0 ≤ τ)
    (hστ : r*(s+t)-2*j'-x ≤ σ+τ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hP : P=(W-b)*(S-s)+(W-a)*(T-t)+(W-b)*α+(W-A)*β+
         σ*(X-U)+τ*(Y-V)) :
    r*((W-3/2+C)*(s+t)-i*(s+t)-x*s/2)-3*j'-3*x/2 ≤ P := by
  have h1 := mul_le_mul_of_nonneg_left hU hσ'
  have h2 := mul_le_mul_of_nonneg_left hV hτ'
  have h3 := mul_le_mul_of_nonneg_left hστ hC
  have h4 := mul_le_mul_of_nonneg_left (hσ.trans_le (min_le_left _ _)) hi
  have h5 := mul_le_mul_of_nonneg_left (hτ.trans_le (min_le_left _ _)) hi
  have h6 := mul_le_mul_of_nonneg_left (hτ.trans_le (min_le_left _ _)) hx
  have h7 := mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hwb)
  have h8 := mul_le_mul_of_nonneg_left hT (show 0 ≤ W-a from by linarith only [hwb,ha,hb,hx])
  have h9 := mul_nonneg (sub_nonneg.mpr hwb) hα
  have h10 := mul_nonneg (sub_nonneg.mpr hwA) hβ
  rw [ha,hb] at hP
  rw [hb] at h7 h9
  rw [ha] at h8
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,hP,
    mul_le_mul_of_nonneg_right hC' (add_nonneg (add_nonneg hj hj) hx)]

theorem price
    (hw : W ≤ 3) (hs : s ≤ 9/4) (ht : s+t=3-i)
    (hx : 0 ≤ x) (hi : 0 ≤ i) (hC : C ≤ 3/2)
    (hr : 0 ≤ r) (hr' : r ≤ 5/6)
    (hP : r*((W-3/2+C)*(s+t)-i*(s+t)-x*s/2)-3*j'-3*x/2 ≤ P) :
    3*r*(W-3/2+C)-5*i-5*x/2-3*j' ≤ P := by
  have h1 : r*(W-3/2+C+3-i) ≤ 5 := by
    linarith only [mul_le_mul_of_nonneg_left (show W-3/2+C+3-i ≤ 6 from by
      linarith only [hw,hC,hi]) hr,hr']
  have h2 : r*s ≤ 2 := by linarith only [mul_le_mul_of_nonneg_left hs hr,hr']
  rw [ht] at hP
  linarith only [hP,mul_le_mul_of_nonneg_left h1 hi,mul_le_mul_of_nonneg_left h2 hx]

#print axioms gains
#print axioms slopes
#print axioms movement
#print axioms price

end ThreeCubesResearch.IX.LossMove
