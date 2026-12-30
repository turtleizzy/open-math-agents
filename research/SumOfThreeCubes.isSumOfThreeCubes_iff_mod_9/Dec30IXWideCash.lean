import Mathlib

/-! Scalar charges with a full-size middle evaluation and variable external width. -/
namespace ThreeCubesResearch.IX.WideCash

variable {e a b l m i c d h β ρ K s t u v w r q n y W L B I H x : ℝ}

/-- Either determinant term can pay for an evaluated denominator. -/
theorem scalar_step {f z C j : ℝ}
    (hf : 3*f < z+3*ρ-j) (hp : 0 ≤ ρ)
    (hs : 2*C+j ≤ 3*(K+2*e+1-i))
    (hdet : z ≤ C-ρ ∨ f ≤ C-ρ-(K+2*e+1-i)) :
    3*f ≤ C+2*ρ-j := by
  rcases hdet with hz|hz
  · linarith
  linarith

/-- Strict side tie without cancellation, at the original finite degrees.
The `u+v` alternative is a separate comparison below. -/
theorem no_sparse_small
    (hi : 1 ≤ i) (hc : 2*i*W ≤ c) (hw : 2 ≤ W) (hd : 0 ≤ d)
    (hl : l ≤ m) (he : e=l+m)
    (hp : 0 ≤ ρ) (hH : H=t+v-i)
    (ht : 3*t ≤ (e+m+1/2)*W-d+2*ρ-2)
    (hv : v ≤ (l+1/2)*W-c-ρ)
    (hlo : e*W+1/2+H < n) (hsp : n ≤ 2*H+2*i+2) : False := by
  rw [he] at ht hlo
  linarith only [hi,hc,hw,hd,hp,hH,ht,hv,hlo,hsp,
    mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ W),
    mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hw)]

theorem no_sparse_large
    (hi : 0 ≤ i) (hc : 2*I ≤ c) (hI : 2*i ≤ I) (hd : 0 ≤ d)
    (hw : 2 ≤ W) (hl : l ≤ m) (he : l+m=1) (hb : b=1+m)
    (hadd : L+B=W) (hB : 2*m ≤ B)
    (hprice : W-B/2+3*I/2+d/2-b/2 ≤ β)
    (hu : u+i ≤ L-c-β) (hv : v ≤ L-c-β)
    (hlo : W+H ≤ n) (hsp : n ≤ 2*H+2*i)
    (hspan : n ≤ 3+u+v) : False := by
  linarith

theorem determinant_slack (hw : 2 ≤ W)
    (h0 : 1/2 ≤ m) (hB : B=m*W)
    (hd : d ≤ B) (hd' : 2*d ≤ 3*(3-W)) (hi : i ≤ h)
    (ha : a=2-m) (hK : 2*B-d-a+h ≤ K) :
    2*(W+B-d) < 3*(K+2-i) := by
  have hm : W/2 ≤ B := by
    rw [hB]
    linarith only [mul_nonneg (sub_nonneg.mpr h0) (by linarith only [hw] : 0 ≤ W)]
  linarith

/-- Bound both charges by the same affine function of exponents. -/
theorem cancellation_caps
    (hi : 0 ≤ i) (hc : 2*I ≤ c) (hI : 2*i ≤ I)
    (hw : 2 ≤ W) (hx : 0 ≤ x) (hb : b=(3+x)/2)
    (hadd : L+B=W) (hB : B=(1+x)*W/2)
    (hprice : W-B/2+3*I/2+d/2-b/2 ≤ β)
    (hu : u+i ≤ L-c-min ρ β) (hv : v ≤ L-c-min ρ β)
    (hs : 3*s ≤ W+B-d+2*ρ) (ht : 3*t ≤ W+B-d+2*ρ)
    (hspan : 3-i ≤ s+t) :
    u+i ≤ 5*W/4-9/4-x/4-13*i/4-d/2 ∧
    v ≤ 5*W/4-9/4-x/4-13*i/4-d/2 := by
  have hm : W/2+x ≤ B := by
    rw [hB]
    linarith only [mul_nonneg hx (sub_nonneg.mpr hw)]
  rcases le_total ρ β with hp|hp
  · rw [min_eq_left hp] at hu hv
    exact ⟨by linarith, by linarith⟩
  rw [min_eq_right hp] at hu hv
  exact ⟨by linarith, by linarith⟩

theorem width_caps {z : ℝ}
    (hi : 0 ≤ i) (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hw : 2 ≤ W) (hz : z=3-W)
    (hB : B=(1+x)*W/2) (hI : I=i*W)
    (hi' : i ≤ h)
    (hbd : (3+3*x)*W+14*I+4*h+2*d ≤ 9-x) :
    0 ≤ z ∧ z ≤ 1 ∧ x ≤ 3*z/7 ∧ i ≤ 3*z/32 ∧
    2*d ≤ 3*z ∧ x*W+10*i ≤ z ∧
    B ≤ 3/2 ∧ 14*i+3*x*W+x ≤ 3*z := by
  have hm := mul_nonneg hx (sub_nonneg.mpr hw)
  have hn := mul_nonneg hi (sub_nonneg.mpr hw)
  have hw0 : 0 ≤ W := by linarith only [hw]
  have hmx := mul_nonneg hx hw0
  have hmi := mul_nonneg hi hw0
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms scalar_step
#print axioms no_sparse_small
#print axioms no_sparse_large
#print axioms determinant_slack
#print axioms cancellation_caps
#print axioms width_caps

end ThreeCubesResearch.IX.WideCash
