import Mathlib

/-! Near the smallest ratio of the two widths, the midpoint costs have little slack. -/
namespace ThreeCubesResearch.IX.Pade

variable {z W B L x i I c d β ρ h s t u v n H b N y J Δ ω ω' : ℝ}

/-- First obtain a slightly relaxed span bound. After using it
once, both support intervals have their outer endpoints in order. -/
theorem span
    (hW : W=2+z) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hi' : 32*i ≤ 3*(1-z))
    (hh : H=s+u) (hh' : H=t+v-i)
    (hs : 3*s ≤ 3*W+1/2) (ht : 3*t ≤ 3*W+1/2)
    (hn : W+H ≤ n) (hn' : n ≤ 2*H+2*i)
    (hc : n ≤ 3+u+v+max 0 (s-3+i)+max 0 (t-3))
    (hu : u+i ≤ W/2) (hv : v ≤ W/2) :
    n ≤ 3+u+v ∧ 2*W-3-2*i ≤ u+v := by
  have h1 : max 0 (s-3+i) ≤ 1/6 := max_le (by norm_num) (by linarith)
  have h2 : max 0 (t-3) ≤ 1/6 := max_le (by norm_num) (by linarith)
  have h3 : n ≤ 3+u+v+1/3 := by linarith only [hc,h1,h2]
  have h4 : s-3+i ≤ 0 := by linarith only [hn,h3,hW,hz,hi',hh,hv]
  have h5 : t-3 ≤ 0 := by linarith only [hn,h3,hW,hz,hh',hu]
  rw [max_eq_left h4,max_eq_left h5] at hc
  constructor <;> linarith only [hc,hn,hn']

theorem low_price
    (hW : W=2+z) (hz : 0 ≤ z) (hx : 0 ≤ x)
    (hi : 0 ≤ i) (hI : I=i*W)
    (hB : B=(1+x)*W/2) (hL : L+B=W) (hb : b=(3+x)/2)
    (hc : 2*I ≤ c) (hd : 0 ≤ d)
    (hβ : W-B/2+3*I/2+d/2-b/2 ≤ β)
    (hu : u+i ≤ L-c-min ρ β+z) (hv : v ≤ L-c-min ρ β+z)
    (hn : 2*W-3-2*i ≤ u+v) : ρ < β := by
  by_contra! h
  rw [min_eq_right h] at hu hv
  have h2 : 2 ≤ W := by linarith only [hW,hz]
  linarith only [hW,hz,hI,hB,hL,hb,hc,hd,hβ,hu,hv,hn,hi,hx,
    mul_le_mul_of_nonneg_left h2 hi,mul_le_mul_of_nonneg_left h2 hx]

theorem budget
    (hB : B=(1+x)*W/2) (hL : L+B=W)
    (hs : s=W/2+Δ-i+y+J) (ht : t=W/2+Δ-i+y-J)
    (hu : u+i=W/2-y-J) (hv : v=W/2-y+J)
    (h1 : 3*s ≤ W+B-d+2*ρ) (h2 : 3*t ≤ W+B-d+2*ρ)
    (h3 : u+i ≤ L-c-ρ+z) (h4 : v ≤ L-c-ρ+z) :
    3*Δ+y+5*|J|+d+2*c-3*i+x*W/2 ≤ 2*z := by
  rcases le_total 0 J with h|h
  · rw [abs_of_nonneg h]
    linarith only [hB,hL,hs,h1,h4,hv]
  rw [abs_of_nonpos h]
  linarith only [hB,hL,ht,h2,h3,hu]

theorem controls
    (hz : 0 ≤ z) (hW : W=2+z) (hx : 0 ≤ x) (hi : 0 ≤ i)
    (hB : B=(1+x)*W/2) (hL : L+B=W) (hb : b=(3+x)/2)
    (hs : s=W/2+Δ-i+y+J) (hv : v=W/2-y+J)
    (hv' : v ≤ B-d+i)
    (hc : (2*i+ω)*W ≤ c) (ho : 0 ≤ ω) (hd : ω'*W ≤ d) (ho' : 0 ≤ ω')
    (hN : 2*B-d+x+i ≤ N)
    (hD : 0 ≤ Δ) (hy : c+x*W/2+|J| ≤ y)
    (hbgt : 3*Δ+y+5*|J|+d+2*c-3*i+x*W/2 ≤ 2*z) :
    9*i ≤ 2*z ∧ 3*Δ ≤ 2*z ∧ i+(ω+ω')/2 ≤ z/2 ∧
    (B-d-v+i)+(L-c-v) ≤ 4*z ∧ 1/2 ≤ N+s-b-v := by
  have h2 : 2 ≤ W := by linarith only [hW,hz]
  have hc' : 4*i+2*ω ≤ c := by
    linarith only [hc,mul_le_mul_of_nonneg_right h2 (add_nonneg (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 2) hi) ho)]
  have hd' : 2*ω' ≤ d := by linarith only [hd,mul_le_mul_of_nonneg_right h2 ho']
  have hX := mul_nonneg hx (show 0 ≤ W from by linarith only [h2])
  have hJ := abs_nonneg J
  have hj := le_abs_self J
  have hj' := neg_le_abs J
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms span
#print axioms low_price
#print axioms budget
#print axioms controls

end ThreeCubesResearch.IX.Pade
