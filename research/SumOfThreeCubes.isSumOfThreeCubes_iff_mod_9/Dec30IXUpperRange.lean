import Mathlib

/-! Bounds at the two far weights of a noncancelling tie. -/
namespace ThreeCubesResearch.IX.Upper

variable {x z W B L h i I c d a b s t u v y j Δ N M σ τ ρ : ℝ}

theorem tie_budget
    (hB : B=(1+x)*W/2)
    (hs : s=W/2+Δ-i+y+j) (ht : t=W/2+Δ-i+y-j)
    (hu : u+i=W/2-y-j) (hv : v=W/2-y+j)
    (h1 : 3*s ≤ W+B-d+2*ρ) (h2 : 3*t ≤ W+B-d+2*ρ)
    (h3 : u+i ≤ B-d+i-ρ+z) (h4 : v ≤ B-d+i-ρ+z) :
    3*Δ+y+5*|j|+3*d-5*i-3*x*W/2 ≤ 2*z := by
  rcases le_total 0 j with h|h
  · rw [abs_of_nonneg h]
    linarith only [hB,hs,h1,h4,hv]
  rw [abs_of_nonpos h]
  linarith only [hB,ht,h2,h3,hu]

theorem bounds
    (hz : 0 < z) (hW : W=2+z) (hW' : W ≤ 3)
    (hx : 0 ≤ x) (hi : 0 ≤ i)
    (hi' : 9*i ≤ 2*z) (hi'' : 32*i ≤ 3*(1-z))
    (hI : I=i*W) (hh : h ≤ 2*i)
    (hB : B=(1+x)*W/2)
    (ha : 9/7 ≤ a)
    (hy : 4*i+|j| ≤ y) (hy' : 2*y+Δ ≤ 1-z+i)
    (hΔ : 0 ≤ Δ)
    (hs : s=W/2+Δ-i+y+j) (ht : t=W/2+Δ-i+y-j)
    (hu : u+i=W/2-y-j) (hv : v=W/2-y+j)
    (hu' : u+i ≤ B-d+i) (hv' : v ≤ B-d+i) :
    1 ≤ s ∧ 1 ≤ t ∧ s ≤ 2-z/2 ∧ t ≤ 2-z/2 ∧
    h+I ≤ u ∧ t-a-u ≤ 0 ∧ d < (W-1)/2+2*x+8*i ∧
    d ≤ y+x*W/2+i ∧ y ≤ 1/2 := by
  have hj := le_abs_self j
  have hj' := neg_le_abs j
  have hw' := mul_le_mul_of_nonneg_left hW' hi
  have hw'' := mul_le_mul_of_nonneg_left hW' hx
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals linarith

theorem endpoint
    (hw : W=2+z) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hx : 0 ≤ x) (hx' : (3*W+1)*x ≤ 3*(1-z))
    (hB : B=(1+x)*W/2) (ha : a=(3-x)/2) (hb : b=(3+x)/2)
    (hN : N ≤ B/2+3*b/2) (hM : M ≤ N-x)
    (hs : s ≤ 2-z/2) (ht : t ≤ 2-z/2)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hσ' : 3*σ ≤ 2*z) (hτ' : 3*τ ≤ 2*z) :
    N+s+(1+W)*σ < (2+W)*b ∧ M+t+(1+W)*τ < (2+W)*a := by
  have h1 : W ≤ 3 := by linarith only [hw,hz']
  have h2 : 2 ≤ W := by linarith only [hw,hz]
  have h3 : 3*x*(W+1)/4 ≤ 27*(1-z)/28 := by
    linarith only [hx',mul_le_mul_of_nonneg_right h2 hx]
  have h4 : 0 ≤ W*x := mul_nonneg (by linarith only [h2]) hx
  have h5 := mul_le_mul_of_nonneg_right h1 hσ
  have h6 := mul_le_mul_of_nonneg_right h1 hτ
  rw [hb,hB] at hN
  rw [ha,hb]
  constructor <;> linarith

#print axioms tie_budget
#print axioms bounds
#print axioms endpoint

end ThreeCubesResearch.IX.Upper
