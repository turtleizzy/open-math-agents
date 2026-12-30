import Mathlib

/-! A two-step internal root budget with a separate angular penalty. -/
namespace ThreeCubesResearch.IX.LossRoots

/-- On one annulus, A P + B R = τ T and R has a unique active
index.  Pairing root distances exchanges the excess of A at the B roots
and the excess of B at the A roots. Each unmatched root of P costs at
most M + ε.  The measures nA, nB, nP can be normalized by a common degree. -/
theorem annulus {M ε Z a b p r t nA nB nP sumA sumB : ℝ}
    (hM : 0 ≤ M+ε) (hA : 0 ≤ nA) (hB : 0 ≤ nB) (hP : 0 ≤ nP)
    (hZ : Z ≤ M+t-p) (hcost : Z-a ≤ M+ε)
    (heq : sumA - a*nB = sumB - b*nA)
    (hlo : a*nB ≤ sumA) (hroot : (M+t-r)*nA ≤ sumB)
    (hdom : a+p < M+t → b+r = a+p ∧ nB = nA+nP) :
    Z*nB - (M+ε)*nP ≤ sumA := by
  rcases le_or_gt Z a with h|h
  · linarith only [hlo, mul_le_mul_of_nonneg_right h hB, mul_nonneg hM hP]
  obtain ⟨hr, hn⟩ := hdom (by linarith only [hZ,h])
  have h1 := mul_le_mul_of_nonneg_right hZ hA
  have h2 := mul_le_mul_of_nonneg_right hcost hP
  rw [hn] at heq ⊢
  rw [show b=a+p-r by linarith only [hr]] at heq
  linarith only [heq,hroot,h1,h2]


theorem split {θ u v w W : ℝ}
    (hw : 0 ≤ W) (hθ : 0 ≤ θ)
    (hu : u=min θ 1) (hv : v=min (max (θ-1) 0) 1) (hw' : w=min (max (θ-2) 0) W) :
    0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ 0 ≤ w ∧
    (θ < 2+W → θ = u+v+w) ∧ (2+W ≤ θ → u=1 ∧ v=1 ∧ w=W) := by
  rw [hu,hv,hw']
  refine ⟨le_min hθ zero_le_one,min_le_right _ _,
    le_min (le_max_right _ _) zero_le_one,le_min (le_max_right _ _) hw,?_,?_⟩
  · intro h
    rcases le_total θ 2 with h2|h2
    · rw [max_eq_right (by linarith : θ-2 ≤ 0),min_eq_left hw]
      rcases le_total θ 1 with h1|h1
      · rw [min_eq_left h1,max_eq_right (by linarith : θ-1 ≤ 0),min_eq_left zero_le_one]
        ring
      rw [min_eq_right h1,max_eq_left (by linarith : 0 ≤ θ-1),
        min_eq_left (by linarith : θ-1 ≤ 1)]
      ring
    rw [min_eq_right (by linarith : 1 ≤ θ),max_eq_left (by linarith : 0 ≤ θ-1),
      min_eq_right (by linarith : 1 ≤ θ-1),max_eq_left (by linarith : 0 ≤ θ-2),
      min_eq_left (by linarith : θ-2 ≤ W)]
    ring
  intro h
  rw [min_eq_right (by linarith : 1 ≤ θ),max_eq_left (by linarith : 0 ≤ θ-1),
    min_eq_right (by linarith : 1 ≤ θ-1),max_eq_left (by linarith : 0 ≤ θ-2),
    min_eq_right (by linarith : W ≤ θ-2)]
  exact ⟨rfl,rfl,rfl⟩

/-- At distances at least W+2 the target is nonpositive even with
the extra gain on the specified rational factors. -/
theorem internal {M θ b C t d p y ε u x v w z Z W : ℝ}
    (hw : 0 ≤ W) (hθ : 0 ≤ θ)
    (hu : u=min θ 1) (hv : v=min (max (θ-1) 0) 1) (hw' : w=min (max (θ-2) 0) W)
    (hZ : Z=M+t*u+d*v-b*(u+v)-C*w)
    (ht : t*u+d*v ≤ y)
    (hp : p ≤ b*θ) (hb : 0 ≤ b) (hc : b ≤ C)
    (hd : d ≤ b) (hd' : t+d ≤ 2*b)
    (hε : 0 ≤ ε) (hx : x*u ≤ z) (hx' : t-b-x ≤ ε) :
    Z-z ≤ M+ε ∧ (θ < 2+W → Z ≤ M+y-p) ∧ (2+W ≤ θ → Z+(W*C-M) ≤ 0) := by
  obtain ⟨hu0,hu1,hv0,hw0,he,hf⟩ := split hw hθ hu hv hw'
  refine ⟨?_,?_,?_⟩
  · linarith only [hZ,hx,mul_le_mul_of_nonneg_right hx' hu0,
      mul_le_mul_of_nonneg_left hu1 hε,mul_le_mul_of_nonneg_right hd hv0,
      mul_nonneg (hb.trans hc) hw0]
  · intro h
    rw [he h] at hp
    linarith only [hZ,hp,ht,mul_le_mul_of_nonneg_right hc hw0]
  intro h
  obtain ⟨h1,h2,h3⟩ := hf h
  rw [h1,h2,h3] at hZ
  linarith only [hZ,hd']

theorem root_cost {W M k a b B g h z ι w r s d X Y Z C D f L U ε : ℝ}
    (hh : 0 ≤ h) (hL : L+s ≤ k+a+b)
    (hX : Z ≤ X) (hY : Y ≤ Z+C)
    (hres : (k+a)*h + (k+b)*M + L*(g-h) - b*(X-h) - B*(Y-X)
              + s*(U-h)+d*(X-U)+(W*B-M)*r - (M+ε)*ι ≤ w)
    (hAr : w ≤ f + k*(M-W))
    (hB : b ≤ B) (hC : 0 ≤ B) (hD : D ≤ L*g) (hz : z ≤ (W*B-M)*r) :
    W*k ≤ f - b*M - D + b*Z + B*C - z - s*U - d*(X-U) + (M+ε)*ι := by
  linarith only [hres,hAr,hD,hz,mul_le_mul_of_nonneg_right hL hh,
    mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr hB),
    mul_le_mul_of_nonneg_left hY hC]

#print axioms annulus
#print axioms split
#print axioms internal
#print axioms root_cost

end ThreeCubesResearch.IX.LossRoots
