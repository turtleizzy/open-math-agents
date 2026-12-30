import Mathlib

/-! Reaching both outside weights before bounding the two internal losses. -/
namespace ThreeCubesResearch.IX.Upper

variable {W a b x B h i I d j y Δ s t u v σ τ k r z f H N M Y g g' w L U : ℝ}

/-- The second part of the internal order gain continues to the far
weight. This version retains the midpoint order U. -/
theorem slope {θ r X Z A p C : ℝ}
    (hW : 0 ≤ W) (hθ : 0 ≤ θ)
    (hσ : σ ≤ b)
    (hr : r=min θ 1) (hX : X=min (max (θ-1) 0) (1+W))
    (hZ : Z=N+s*r+σ*X-b*(r+X))
    (hA : s*r+σ*X ≤ A) (hp : p ≤ b*θ)
    (hC : u*r ≤ C) (hu : s-b-u ≤ 0)
    (hY : N+s+(1+W)*σ ≤ (2+W)*b) :
    Z-C ≤ N ∧ (θ < 2+W → Z ≤ N+A-p) ∧ (2+W ≤ θ → Z ≤ 0) := by
  have hr' : 0 ≤ r := by rw [hr]; exact le_min hθ zero_le_one
  have hX' : 0 ≤ X := by
    rw [hX]
    exact le_min (le_max_right _ _) (add_nonneg zero_le_one hW)
  refine ⟨?_,?_,?_⟩
  · linarith only [hZ,hC,mul_nonpos_of_nonpos_of_nonneg hu hr',
      mul_le_mul_of_nonneg_right hσ hX']
  · intro he
    have hx : θ = r+X := by
      rw [hr,hX]
      rcases le_total θ 1 with h|h
      · rw [min_eq_left h,max_eq_right (by linarith : θ-1 ≤ 0),
          min_eq_left (by linarith : 0 ≤ 1+W)]
        ring
      rw [min_eq_right h,max_eq_left (by linarith : 0 ≤ θ-1),
        min_eq_left (by linarith : θ-1 ≤ 1+W)]
      ring
    rw [hx] at hp
    linarith only [hZ,hA,hp]
  intro he
  rw [hr,hX,min_eq_right (by linarith : 1 ≤ θ),
    max_eq_left (by linarith : 0 ≤ θ-1),min_eq_right (by linarith : 1+W ≤ θ-1)] at hZ
  linarith only [hZ,hY]

/-- One leading pair of the resultant and its height. -/
theorem charge
    (hw : 0 ≤ W) (hz : 0 ≤ z) (hL : L+s ≤ k+a+b)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ b)
    (hY : Y ≤ N+s+(1+W)*σ-h)
    (hA : (1+W)*b+U-N-s+h ≤ 3+W/2)
    (hr : (k+a)*z+(k+b)*N+L*(g-z)-b*(Y-z)+s*(U-z)+σ*(Y-U)-H ≤ w)
    (hf : w ≤ f+k*(N-W)) :
    W*k ≤ f-L*g-b*h-s*(U-b)+H+(3+W/2)*σ := by
  linarith only [hr,hf,mul_le_mul_of_nonneg_right hL hz,
    mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr hσ'),
    mul_le_mul_of_nonneg_right hA hσ,
    mul_nonneg (sq_nonneg σ) (add_nonneg zero_le_one hw)]

theorem rates {U' : ℝ}
    (hW : 0 ≤ W) (hx : 0 ≤ x) (hh : i ≤ h) (hr : 0 ≤ r)
    (hΔ : 0 ≤ Δ) (hy : i ≤ y) (hd : d ≤ y+x*W/2+i)
    (hb : b=(3+x)/2) (ha : a=(3-x)/2)
    (hM : M=(1+x)*W-d+r) (hN : N=M+x+h)
    (hs : s=W/2+Δ-i+y+j) (ht : t=W/2+Δ-i+y-j)
    (hu : u+i=W/2-y-j) (hv : v=W/2-y+j)
    (hU : U=b+v-i) (hU' : U'=a-h+i+u) :
    (1+W)*b+U-N-s+h ≤ 3+W/2 ∧ (1+W)*a+U'-M-t ≤ 3+W/2 := by
  rw [hU,hU',ha,hb]
  have hX := mul_nonneg hx hW
  constructor <;> linarith

/-- Combining the rational factors and the value bounds in the opposite
chart gives the two second lower bounds on degrees. -/
theorem height {q q' α ε S X C : ℝ}
    (hN : N=M+x+h)
    (hq : 0 ≤ q) (ha : g ≤ α)
    (hC : C ≤ I)
    (hX : S+W*q' ≤ X)
    (hY : Y=N+X-h-C)
    (hY' : Y ≤ S+x+M-α+ε-q+W*q') :
    g-I ≤ ε := by
  linarith only [hN,hq,ha,hC,hX,hY,hY']

#print axioms slope
#print axioms charge
#print axioms rates
#print axioms height

end ThreeCubesResearch.IX.Upper
