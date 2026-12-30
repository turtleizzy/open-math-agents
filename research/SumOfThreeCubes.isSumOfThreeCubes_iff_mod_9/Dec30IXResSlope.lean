import Mathlib

/-! Accounting for p-adic roots of one member of a polynomial syzygy. -/
namespace ThreeCubesResearch.IX.Res

/-- On one annulus, A P + B R = τ T and R has a unique active
index.  Pairing root distances exchanges the excess of A at the B roots
and the excess of B at the A roots. Each unmatched root of P costs at
most M.  The measures nA, nB, nP can be normalized by a common degree. -/
theorem annulus {M Z a b p r t nA nB nP sumA sumB : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ nA) (hB : 0 ≤ nB) (hP : 0 ≤ nP)
    (hZ : Z ≤ M+t-p) (hcost : Z-a ≤ M)
    (heq : sumA - a*nB = sumB - b*nA)
    (hlo : a*nB ≤ sumA) (hroot : (M+t-r)*nA ≤ sumB)
    (hdom : a+p < M+t → b+r = a+p ∧ nB = nA+nP) :
    Z*nB - M*nP ≤ sumA := by
  rcases le_or_gt Z a with h|h
  · linarith only [hlo, mul_le_mul_of_nonneg_right h hB, mul_nonneg hM hP]
  obtain ⟨hr, hn⟩ := hdom (by linarith only [hZ,h])
  have h1 := mul_le_mul_of_nonneg_right hZ hA
  have h2 := mul_le_mul_of_nonneg_right hcost hP
  rw [hn] at heq ⊢
  rw [show b=a+p-r by linarith only [hr]] at heq
  linarith only [heq,hroot,h1,h2]

/-- The external annulus gains up to two scale units of order from a
full lower bound at distance two. -/
theorem external {M t θ p u J : ℝ}
    (hM : 0 ≤ M) (h0 : 0 ≤ θ)
    (ht : (1-J)*θ ≤ t) (hp : p ≤ J*θ)
    (hu : (M+2-4*J)*θ/2 ≤ u) :
    M+(1-2*J)*θ ≤ M+t-p ∧ M+(1-2*J)*θ-u ≤ M := by
  exact ⟨by linarith, by linarith only [hu, mul_nonneg hM h0]⟩

/-- At the internal end the target order decreases with slope at most
δ/2 up to two and then with slope at most b. At distance four or
greater we retain the full surplus on each specified rational root. -/
theorem internal {M θ b T P δ t : ℝ}
    (h0 : 0 ≤ θ) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (ht : (min θ 2)*T/2 ≤ t)
    (hp : P ≤ b*θ) (hT : 2*b-T ≤ δ) :
    M - δ/2*min θ 2 - b*min (max (θ-2) 0) 2 ≤ M ∧
    (θ < 4 → M - δ/2*min θ 2 - b*min (max (θ-2) 0) 2 ≤ M+t-P) ∧
    (4 ≤ θ → M - δ/2*min θ 2 - b*min (max (θ-2) 0) 2 + (2*b-M) ≤ 0) := by
  refine ⟨?_,?_,?_⟩
  · have h1 : 0 ≤ min θ 2 := le_min h0 (by norm_num)
    have h2 : 0 ≤ min (max (θ-2) 0) 2 := le_min (le_max_right _ _) (by norm_num)
    linarith only [mul_nonneg hδ h1, mul_nonneg hb h2]
  · intro h4
    rcases le_total θ 2 with h|h
    · rw [min_eq_left h] at ht ⊢
      rw [max_eq_right (by linarith only [h] : θ-2 ≤ 0), min_eq_left (by norm_num : (0:ℝ) ≤ 2)]
      linarith only [ht,hp,mul_le_mul_of_nonneg_right hT h0]
    rw [min_eq_right h] at ht ⊢
    rw [max_eq_left (by linarith only [h] : 0 ≤ θ-2), min_eq_left (by linarith only [h4] : θ-2 ≤ 2)]
    linarith only [hT,hp,ht]
  · intro h
    rw [min_eq_right (by linarith only [h] : 2 ≤ θ),
      max_eq_left (by linarith only [h] : 0 ≤ θ-2), min_eq_right (by linarith only [h] : 2 ≤ θ-2)]
    linarith only [hδ]

/-- Insert the three sums of truncated distances into the p-adic
resultant bound. The variables a and B here refer to the degree
offset of the second form and the slope cap, respectively. -/
theorem root_cost {M k a b B g h z ι w r δ X Y Z C D f L : ℝ}
    (hh : 0 ≤ h) (hδ : 0 ≤ δ) (hD : δ ≤ 2*B) (hL : L ≤ k+a)
    (hX : Z ≤ X) (hY : Y ≤ Z+C)
    (hres : (k+a)*h + (k+b)*M + L*(g-h) - δ/2*(X-h) - B*(Y-X)
              + (2*B-M)*r - M*ι ≤ w)
    (hAr : w ≤ f + k*(M-2))
    (hC : 0 ≤ B) (hD' : D ≤ L*g) (hz : z ≤ (2*B-M)*r) :
    2*k ≤ f - b*M - D + δ/2*Z + B*C - z + M*ι := by
  linarith only [hres,hAr,hD',hz,
    mul_nonneg hδ hh, mul_le_mul_of_nonneg_right hL hh,
    mul_le_mul_of_nonneg_left hX (by linarith only [hD] : 0 ≤ 2*B-δ),
    mul_le_mul_of_nonneg_left hY hC]

/-- Removing k copies of the finite and infinite defect. -/
theorem sylvester {a b A B k M L W G g : ℝ}
    (h : G + k*(L-M) ≤ (k+a)*B+(k+b)*A-k*g)
    (hL : L = A+B+2-g) (hw : W = a*B+b*A) :
    G ≤ W + k*(M-2) := by
  rw [hL] at h
  linarith only [h,hw]

#print axioms annulus
#print axioms external
#print axioms internal
#print axioms root_cost
#print axioms sylvester

end ThreeCubesResearch.IX.Res
