import Mathlib

/-! Degree and multiplicity bounds with two variable exterior gaps. -/
namespace ThreeCubesResearch.IX.WideRange

variable {z d W r Q i x s t v u ρ B a b Δ D G A C X Y S T : ℝ}

theorem before_gains (hW : W=3-z) (hz : 0 ≤ z) (hB : B=(1+x)*W/2)
    (hbd : x*W+10*i ≤ z) (hi : 0 ≤ i)
    (hd : 0 ≤ d) (hG : G=3-i)
    (hu : u+i ≤ Q) (hv : v ≤ Q) (hu' : 0 ≤ u) (hv' : 0 ≤ v)
    (hρ : ρ ≤ B-d-u) (hρ' : ρ ≤ B-d+i-v)
    (hs : 3*s ≤ W+B-d+2*ρ) (ht : 3*t ≤ W+B-d+2*ρ)
    (htie : s+u=t+v-i) :
    s < G ∧ t < G ∧
    s ≥ (s+t-Q)/2 ∧ t ≥ (s+t-Q)/2 ∧
    7*s ≥ 5*(s+t)-W-3*B-2*i ∧ 7*t ≥ 5*(s+t)-W-3*B-2*i := by
  exact ⟨by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

theorem increase (hG : G=3-i) (hi : 0 ≤ i)
    (hW : W=3-z) (hB : B=(1+x)*W/2) (hbd : x*W+10*i ≤ z)
    (hd : 0 ≤ d)
    (hQ : Q ≤ 5*W/4-9/4-x/4-13*i/4-d/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : s ≥ (s+t-Q)/2)
    (hs' : 7*s ≥ 5*(s+t)-W-3*B-2*i)
    (hw : G ≤ s+t) (hS : s+r*(G-t) ≤ S) :
    (1+r)*(G-Q)/2 ≤ S ∧
    (1+r)*(3/4+5*z/8+x/8)+i ≤ S ∧
    (1+r)*(15/2+z)/7+i ≤ S := by
  have h1 : (1+r)*(G-Q)/2 ≤ S := by
    linarith only [hS,hs,mul_le_mul_of_nonneg_left hs hr,
      mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hr')]
  have h2 : (1+r)*(3/4+5*z/8+x/8)+i ≤ S := by
    have h : 2*(3/4+5*z/8+x/8+i) ≤ G-Q := by linarith only [hG,hW,hQ,hi,hd]
    linarith only [h1,h,mul_le_mul_of_nonneg_left h hr,mul_nonneg hr hi]
  have h3 : (1+r)*(5*G-W-3*B-2*i) ≤ 7*S := by
    linarith only [hS,hs',mul_le_mul_of_nonneg_left hs' hr,
      mul_le_mul_of_nonneg_left hw (by linarith only [hr'] : 0 ≤ 5-2*r)]
  have h4 : 15/2+z+7*i ≤ 5*G-W-3*B-2*i := by
    linarith only [hG,hW,hB,hbd,hi]
  exact ⟨h1,h2,by linarith only [h3,h4,mul_le_mul_of_nonneg_left h4 hr,mul_nonneg hr hi]⟩

/-- In particular both multiplicities in the opposite frames fit below
the guaranteed multiplicity of the relevant outside cross quotient. -/
theorem far_height
    (hW : W=3-z) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hx : 0 ≤ x) (hxb : 3*x*W+x ≤ 3*z)
    (hr : 31*z/40 ≤ r)
    (h1 : (1+r)*(3/4+5*z/8+x/8)+i ≤ S)
    (h2 : (1+r)*(15/2+z)/7+i ≤ S) :
    z+9/(4*W)+x/2+i < S := by
  have hW' : 2 ≤ W := by linarith only [hW,hz']
  have hp : 0 < 4*W := by linarith only [hW']
  rcases le_total z (2/3) with h|h
  · have h3 : x ≤ 3*z/8 := by
      linarith only [hxb,
        mul_le_mul_of_nonneg_left (by linarith only [hW,h] : 7/3 ≤ W) hx]
    have h4 : 9/(4*W) ≤ 3/4+9*z/28 := by
      apply (div_le_iff₀ hp).mpr
      rw [hW]
      linarith only [mul_nonneg hz (sub_nonneg.mpr h)]
    linarith only [h2,h3,h4,h,sq_nonneg (z-2/3),
      mul_le_mul_of_nonneg_right hr (by linarith only [hz] : 0 ≤ 15/2+z)]
  have h3 : x ≤ 3*z/7 := by
    linarith only [hxb,mul_le_mul_of_nonneg_left hW' hx]
  have h4 : 9/(4*W) ≤ 3/4+3*z/8 := by
    apply (div_le_iff₀ hp).mpr
    rw [hW]
    linarith only [mul_nonneg hz (sub_nonneg.mpr hz')]
  have h5 : 0 ≤ 3/4+5*z/8+x/8 := by linarith only [hx,hz]
  have h6 : (3/8-31*z/320)*x ≤ (3/8-31*z/320)*(3*z/7) :=
    mul_le_mul_of_nonneg_left h3 (by linarith only [hz'])
  linarith only [h1,h,h4,h6,mul_le_mul_of_nonneg_right hr h5,sq_nonneg (z-2/3)]

theorem sylvester_bound {a b c d h k L B : ℝ}
    (ha : a=(3-x)/2) (hb : b=(3+x)/2)
    (hl : L=(1-x)*W/2) (hu : B=(1+x)*W/2)
    (hw : 2 ≤ W) (hx : 0 ≤ x) (hx' : x ≤ 3/7)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hh : 0 ≤ h)
    (hk : W*k ≤ a*(B-d+b)+b*(L-c) ∨ W*k ≤ a*(B-d)+b*(L-c+a-h)) :
    k ≤ 3/2+9/(4*W) := by
  have hp : 0 < W := by linarith only [hw]
  have h1 : 0 ≤ a := by linarith only [ha,hx']
  have h2 : 0 ≤ b := by linarith only [hb,hx]
  have h3 : a*(B-d+b)+b*(L-c)
       = (3/2-x^2/2)*W+(9-x^2)/4-a*d-b*c := by
    rw [ha,hb,hl,hu]
    ring
  have h4 : W*k ≤ 3*W/2+9/4 := by
    rcases hk with h|h <;>
      linarith only [h,h3,sq_nonneg x,mul_nonneg (sq_nonneg x) hp.le,
        mul_nonneg h1 hd,mul_nonneg h2 hc,mul_nonneg h2 hh]
  have hr : 9/(4*W)*W=(9:ℝ)/4 := by field_simp
  exact le_of_mul_le_mul_right (by linarith only [h4,hr] : k*W ≤ (3/2+9/(4*W))*W) hp

theorem transport {k q : ℝ}
    (hz : W=3-z) (hx : 0 ≤ x) (hi : 0 ≤ i)
    (hp : 0 < W)
    (h0 : z+9/(4*W)+x/2+i < S) (h1 : k ≤ 3/2+9/(4*W))
    (h2 : 0 ≤ q) (h3 : q ≤ k+3-W-S) :
    0 < k ∧ q < (3-x)/2 ∧ q < (3+x)/2-i := by
  have hr : 0 < 9/(4*W) := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

#print axioms before_gains
#print axioms increase
#print axioms far_height
#print axioms sylvester_bound
#print axioms transport

end ThreeCubesResearch.IX.WideRange
