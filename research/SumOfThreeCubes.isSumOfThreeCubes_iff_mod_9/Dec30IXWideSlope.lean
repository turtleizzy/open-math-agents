import Mathlib

/-! There are two distinct internal slopes when the late bound is enlarged. -/
namespace ThreeCubesResearch.IX.WideSlope

/-- At the internal end the target order decreases with slope at most
δ/2 up to two and then with slope at most C. At distance two plus W or
greater we retain the full surplus on each specified rational root. -/
theorem internal {M θ b C T P δ t W : ℝ}
    (hw : 0 ≤ W) (h0 : 0 ≤ θ) (hc : 0 ≤ C) (hbc : b ≤ C) (hδ : 0 ≤ δ)
    (ht : (min θ 2)*T/2 ≤ t)
    (hp : P ≤ b*θ) (hT : 2*b-T ≤ δ) :
    M - δ/2*min θ 2 - C*min (max (θ-2) 0) W ≤ M ∧
    (θ < 2+W → M - δ/2*min θ 2 - C*min (max (θ-2) 0) W ≤ M+t-P) ∧
    (2+W ≤ θ → M - δ/2*min θ 2 - C*min (max (θ-2) 0) W + (W*C-M) ≤ 0) := by
  refine ⟨?_,?_,?_⟩
  · have h1 : 0 ≤ min θ 2 := le_min h0 (by norm_num)
    have h2 : 0 ≤ min (max (θ-2) 0) W := le_min (le_max_right _ _) hw
    linarith only [mul_nonneg hδ h1, mul_nonneg hc h2]
  · intro h4
    rcases le_total θ 2 with h|h
    · rw [min_eq_left h] at ht ⊢
      rw [max_eq_right (by linarith only [h] : θ-2 ≤ 0), min_eq_left hw]
      linarith only [ht,hp,mul_le_mul_of_nonneg_right hT h0]
    rw [min_eq_right h] at ht ⊢
    rw [max_eq_left (by linarith only [h] : 0 ≤ θ-2), min_eq_left (by linarith only [h4] : θ-2 ≤ W)]
    linarith only [hT,hp,ht,mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr h)]
  · intro h
    rw [min_eq_right (by linarith only [h,hw] : 2 ≤ θ),
      max_eq_left (by linarith only [h,hw] : 0 ≤ θ-2), min_eq_right (by linarith only [h] : W ≤ θ-2)]
    linarith only [hδ]

/-- Insert the three sums of truncated distances into the p-adic
resultant bound. The variables a and B here refer to the degree
offset of the second form and the slope cap, respectively. -/
theorem root_cost {W M k a b B g h z ι w r δ X Y Z C D f L : ℝ}
    (hh : 0 ≤ h) (hδ : 0 ≤ δ) (hD : δ ≤ 2*B) (hL : L ≤ k+a)
    (hX : Z ≤ X) (hY : Y ≤ Z+C)
    (hres : (k+a)*h + (k+b)*M + L*(g-h) - δ/2*(X-h) - B*(Y-X)
              + (W*B-M)*r - M*ι ≤ w)
    (hAr : w ≤ f + k*(M-W))
    (hC : 0 ≤ B) (hD' : D ≤ L*g) (hz : z ≤ (W*B-M)*r) :
    W*k ≤ f - b*M - D + δ/2*Z + B*C - z + M*ι := by
  linarith only [hres,hAr,hD',hz,
    mul_nonneg hδ hh, mul_le_mul_of_nonneg_right hL hh,
    mul_le_mul_of_nonneg_left hX (by linarith only [hD] : 0 ≤ 2*B-δ),
    mul_le_mul_of_nonneg_left hY hC]

/-- Removing k copies of the finite and infinite defect. -/
theorem sylvester {a b A B k M L X G g W : ℝ}
    (h : G + k*(L-M) ≤ (k+a)*B+(k+b)*A-k*g)
    (hL : L = A+B+W-g) (hw : X = a*B+b*A) :
    G ≤ X + k*(M-W) := by
  rw [hL] at h
  linarith only [h,hw]


theorem external {W M N a b I i g g' A B d : ℝ}
    (ha : W*a=W+A) (hb : W*b=W+B) (hI : I=W*i)
    (hi : 0 ≤ i) (hw : 2 ≤ W)
    (hg : N-g ≤ A-2*I) (hg' : M-g' ≤ B+I)
    (hu : W*b+g'-I ≤ d) :
    W ≤ W*(a-i)+g-N ∧ W*(1-i) ≤ W*b+g'-M ∧
    M+W*(1-2*i) ≤ d := by
  have hp : 0 ≤ I := by rw [hI]; exact mul_nonneg (by linarith) hi
  exact ⟨by linarith, by linarith, by linarith⟩

#print axioms internal
#print axioms root_cost
#print axioms sylvester
#print axioms external

end ThreeCubesResearch.IX.WideSlope
