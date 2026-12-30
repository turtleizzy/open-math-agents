import Dec30IXApexOrder

/-! The final coefficient comparison at a quadratic gap. -/
namespace ThreeCubesResearch.IX.Apex

set_option maxHeartbeats 1000000

variable {w z zz m n n' s s' v h : ℝ}

/-- If the left denominator has valuation at least w, the direct
residual expansion suffices. -/
theorem Budget.lastLarge (b : Budget w z zz m h)
    (j : JetOrder (-z) m n s v)
    (j' : JetOrder (2*w-zz) (m+w) n' s' (w+v))
    (cap : v+3*s+z ≤ ρmax-2*c*z) (hs : w ≤ s) :
    w+h < min (m+s) (min (w-z) (2*w-zz)) := by
  rcases le_or_gt (-z) m with t|t
  · have r := j.combine
    rw [min_eq_left t] at r
    have u := b.small (by linarith)
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith [b.wp]))
  · have u : h < -z := by simpa [max_eq_left t.le] using b.leftBase
    refine lt_min ?_ (lt_min (by linarith) (by linarith [b.wp]))
    rcases le_or_gt (w-zz) m with a|a
    · linarith [b.wp]
    · have e := j.forced t
      have f := j'.forced (by linarith)
      have g : s=s' := by linarith
      have x : max (-zz) m ≤ m+s-w := max_le (by linarith [j'.value]) (by linarith)
      linarith [b.rightBase]

theorem Budget.lastSmall (b : Budget w z zz m h)
    (j : JetOrder (-z) m n s v) (e : Shear w m n n')
    (j' : JetOrder (2*w-zz) (m+w) n' s' (w+v))
    (hs : s < w) :
    h < v+s+s' := by
  have a := j.combine
  have a' := j'.combine
  rcases le_or_gt (-z) m with t|t
  · rw [min_eq_left t] at a
    rcases min_le_iff.mp a' with x|x
    · linarith [b.mean]
    · linarith [b.left,show max (-z) m = m from max_eq_right t]
  · have x := j.forced t
    rcases le_or_gt (w-zz) m with u|u
    · rw [min_eq_left (by linarith)] at a'
      linarith [b.wp]
    · have f := j'.forced (by linarith)
      have g : s=s' := by linarith
      have y := j.firstEq t
      have y' := j'.firstEq (by linarith)
      have q := e.left (by linarith)
      linarith

theorem Budget.lastOpposite (b : Budget w z zz m h)
    (j : JetOrder (-z) m n s v) (e : Shear w m n n')
    (j' : JetOrder (2*w-zz) (m+w) n' s' (w+v))
    (hs : s < w) (ht : w ≤ s') :
    h < v+w+s := by
  rcases le_or_gt (-z) m with t|t
  · rcases le_or_gt (-z) n with u|u
    · have x := j.second
      rw [min_eq_left u] at x
      linarith [b.wz]
    · have y := j.secondEq u
      have x : h < m := by simpa [max_eq_right t] using b.leftBase
      by_contra! hx
      have v1 : w+n < m := by linarith
      have v2 : w+n < 2*w-zz := by linarith [b.wp,j.nonneg]
      have u1 := e.right v1
      have u2 := j'.secondEq (by linarith)
      linarith
  · have x := j.forced t
    rcases le_or_gt (w-zz) m with u|u
    · linarith [b.wp]
    · have f := j'.forced (by linarith)
      linarith

theorem Budget.last (b : Budget w z zz m h)
    (j : JetOrder (-z) m n s v) (e : Shear w m n n')
    (j' : JetOrder (2*w-zz) (m+w) n' s' (w+v))
    (cap : v+3*s+z ≤ ρmax-2*c*z) :
    w+h < max (min (m+s) (min (w-z) (2*w-zz)))
      (w+v+min (w+s) (min (s+s') (w+s'))) := by
  rcases le_or_gt w s with t|t
  · exact (b.lastLarge j j' cap t).trans_le (le_max_left _ _)
  · apply lt_of_lt_of_le _ (le_max_right _ _)
    rcases le_total s' w with u|u
    · have x := b.lastSmall j e j' t
      rw [min_eq_left (show s+s' ≤ w+s' by linarith),
          min_eq_right (show s+s' ≤ w+s by linarith)]
      linarith
    · have x := b.lastOpposite j e j' t u
      rw [min_eq_left (show w+s ≤ min (s+s') (w+s') from le_min (by linarith) (by linarith))]
      linarith

#print axioms Budget.lastLarge
#print axioms Budget.lastSmall
#print axioms Budget.lastOpposite
#print axioms Budget.last

end ThreeCubesResearch.IX.Apex
