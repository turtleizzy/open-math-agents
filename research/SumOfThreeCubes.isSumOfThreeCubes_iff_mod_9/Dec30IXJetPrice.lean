import Dec30IXJetScale

/-! The limiting valuation inequalities for degree one and two. -/
namespace ThreeCubesResearch.IX.Jet

variable {w z zz r rr s ss : ℝ}

/-- A nonzero resultant after removal of the common factor at the
distinguished direction gives (21) of the paper proof. -/
theorem apex (hw : 0 ≤ w) (hz : 0 ≤ z)
    (h : 1-z+r-s ≤ max (τ-2*L*w+2*U-2*c*z) (τ-z+2*U-c*z-κ*w)) :
    2*L*w+(2*c-1)*z-ρmax ≤ s-r := by
  unfold L c ρmax τ U κ at *
  rcases le_max_iff.mp h with h|h <;> linarith

/-- Valuation loss in the mixed case. In the only ambiguous range
the right derivative error lies strictly below the shared value error. -/
theorem mixedPrice (hw : ρmax < w) (hr : 0 ≤ rr) (hrr : rr ≤ (1+2*W)*ρmax)
    (hn : rr < ss →
      min (1+w-zz+rr-ss) (1+w-z) ≤ 1+2*w-zz+rr-2*ss) :
    min (1-zz) (1+w-z) ≤ 1+2*w-zz+rr-2*ss := by
  by_cases hs : ss ≤ rr
  · apply le_trans (min_le_left _ _)
    unfold ρmax W at *
    linarith
  · by_cases hx : ss ≤ w
    · apply le_trans (min_le_left _ _)
      linarith
    · rcases min_le_iff.mp (hn (lt_of_not_ge hs)) with t|t
      · linarith
      · exact le_trans (min_le_right _ _) t

/-- The two possible second coefficient valuations after comparing
the shared value and the first derivative. -/
theorem second (hw : ρmax < w) (hw' : w ≤ W)
    (hz : 0 ≤ z) (hz' : 0 ≤ zz) (hm' : zz ≤ Zplus)
    (hr : r ≤ ρmax) (hr' : 0 ≤ rr) (hs : 0 ≤ s)
    (ha : 2*L*w+(2*c-1)*z-ρmax ≤ s-r)
    (hj : r < s → ss-s=w+z-zz+rr-r ∧ ss ≤ max w s) :
    max (upperA 2 w z zz) (upperD 2 w z zz) <
    max (1+w-max z zz) (min (1+2*w-z+r+ss-2*s) (1+3*w-zz+rr+s-2*ss)) := by
  by_cases t : s ≤ r
  · exact lt_of_lt_of_le (quad hw' hz hz' hm' (.inr (by linarith))) (le_max_left _ _)
  obtain ⟨e,f⟩ := hj (lt_of_not_ge t)
  by_cases tt : w ≤ s
  · rw [max_eq_right tt] at f
    exact lt_of_lt_of_le (quad hw' hz hz' hm' (.inl (by linarith))) (le_max_left _ _)
  rw [max_eq_left (le_of_not_ge tt)] at f
  obtain ⟨m,n⟩ := quadAlt hw' hz hz' hm'
  refine max_lt (lt_of_lt_of_le m (le_max_left _ _)) ?_
  have hh : 0 ≤ w := by unfold ρmax at hw; linarith
  apply lt_of_lt_of_le n
  exact le_trans (le_min (by linarith) (by linarith)) (le_max_right _ _)

/-- The last coefficient after the curvature equality. The first lower
bound comes from the residuals and the second from their determinant. -/
theorem last (hw : ρmax < w) (hw' : w ≤ W)
    (hz : 0 ≤ z) (hz' : 0 ≤ zz) (hm' : zz ≤ Zplus)
    (hr : r ≤ ρmax) (hr' : 0 ≤ rr)
    (ha : 2*L*w+(2*c-1)*z-ρmax ≤ s-r)
    (hj : r < s → ss-s=w+z-zz+rr-r)
    (hc : 3*(ss-s)=w+z-zz+rr-r) :
    max (upperA 2 w z zz) (upperD 2 w z zz) <
    max (min (1+w-zz+s-ss) (min (1+w-z) (1+2*w-zz)))
      (1+w-z+r-3*s+min (w+s) (min (s+ss) (w+ss))) := by
  have hk : r < s → ss=s ∧ z ≤ zz := by
    intro h
    specialize hj h
    constructor <;> linarith
  have hprice := quad hw' hz hz' hm' (by
    rcases le_or_gt s r with t|t
    · exact .inr (by linarith)
    · exact .inl (hk t).2)
  apply lt_of_lt_of_le hprice
  by_cases t : ss ≤ s
  · have hh : 0 ≤ w := by unfold ρmax at hw; linarith
    have h1 := le_max_left z zz
    have h2 := le_max_right z zz
    exact le_trans (le_min (by linarith) (le_min (by linarith) (by linarith)))
       (le_max_left _ _)
  · have h : s ≤ r := le_of_not_gt (fun u => t (hk u).1.le)
    have h2 : 2*s ≤ min (w+s) (min (s+ss) (w+ss)) :=
      le_min (by linarith) (le_min (by linarith) (by linarith))
    apply le_trans _ (le_max_right _ _)
    linarith [le_max_left z zz]

#print axioms apex
#print axioms mixedPrice
#print axioms second
#print axioms last

end ThreeCubesResearch.IX.Jet
