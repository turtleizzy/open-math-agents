import Dec30IXApexScale

/-! Valuation comparisons for the second coefficient after equality of first jets. -/
namespace ThreeCubesResearch.IX.Apex

set_option maxHeartbeats 800000

/-- Real logarithmic orders. The precision, value error, derivative
error and curvature have each had the same common base subtracted. -/
structure JetOrder (r m n s v : ℝ) : Prop where
  nonneg : 0 ≤ s
  value : r ≤ m+s
  first : min r m ≤ n+s
  second : min r n ≤ v+s
  firstEq : m < r → n+s=m
  secondEq : n < r → v+s=n

/-- In an adapted gap basis the derivative error is the sum of
a unit times the value error and Q times the old derivative error. -/
structure Shear (w m n n' : ℝ) : Prop where
  low : min m (w+n) ≤ n'
  left : m < w+n → n' = m
  right : w+n < m → n' = w+n

variable {r w z zz m n n' s s' v v' h : ℝ}

theorem JetOrder.combine (j : JetOrder r m n s v) :
    min r m ≤ v+2*s := by
  have u := j.nonneg
  have t := j.first
  rcases le_min_iff.mp (show min r m ≤ min r (n+s) from
      le_min (min_le_left _ _) t) with ⟨x,y⟩
  rcases min_le_iff.mp j.second with b|b <;> linarith

theorem JetOrder.forced (j : JetOrder r m n s v) (hm : m < r) :
    v+2*s=m := by
  have x := j.firstEq hm
  have y := j.secondEq (by linarith [j.nonneg])
  linarith

theorem Budget.leftBase (b : Budget w z zz m h) : h < max (-z) m := by
  linarith [b.left,le_max_left (-z) m]

theorem Budget.rightBase (b : Budget w z zz m h) : h < max (-zz) m := by
  linarith [b.right,le_max_left (-zz) m]

theorem Budget.linear (b : Budget w z zz m h) (hw : 0 ≤ w)
    (hm : -z ≤ m) (hn : -z ≤ n) (e : Shear w m n n')
    (j : JetOrder (2*w-zz) (m+w) n' s' v') : h < v'+s' := by
  have t : h < m := by simpa [max_eq_right hm] using b.leftBase
  have y : h < n' := lt_of_lt_of_le (lt_min t (by linarith [b.wz])) e.low
  exact lt_of_lt_of_le (lt_min (by linarith [b.wp]) y) j.second

/-- The first product after the shared tangent is subtracted. -/
theorem Budget.quadLeft (b : Budget w z zz m h) (hw : 0 ≤ w)
    (j : JetOrder (-z) m n s v) (e : Shear w m n n')
    (j' : JetOrder (2*w-zz) (m+w) n' s' v') (t : s' ≤ w) :
    w+h < 2*w+v+s+s' := by
  have a : w-zz ≤ m+s' := by linarith [j'.value]
  have y : h < w+n+s' := by
    rcases le_or_gt m (w+n) with x|x
    · linarith [b.wp]
    · have f := e.right x
      rcases min_le_iff.mp j'.first with q|q <;> linarith [b.wp]
  rcases min_le_iff.mp j.second with q|q <;> linarith [b.wz,j'.nonneg]

theorem Budget.quadRight (b : Budget w z zz m h) (hw : 0 ≤ w)
    (j : JetOrder (-z) m n s v) (e : Shear w m n n')
    (j' : JetOrder (2*w-zz) (m+w) n' s' v') (t : s' ≤ w) :
    w+h < w+s+v'+s' := by
  have x : h < m+s := by
    have f : max (-z) m ≤ m+s :=
      max_le j.value (by linarith [j.nonneg])
    exact b.leftBase.trans_le f
  have y : h < w+n+s := by
    rcases min_le_iff.mp j.first with q|q
    · linarith [b.wz]
    · linarith [b.wp,j'.value]
  have u : h < n'+s := by
    rcases min_le_iff.mp e.low with q|q <;> linarith
  rcases min_le_iff.mp j'.second with q|q <;> linarith [j.nonneg,b.wp]

/-- With a large right denominator valuation the residual expansion
itself supplies a strict lower bound. -/
theorem Budget.quadLarge (b : Budget w z zz m h)
    (j : JetOrder (-z) m n s v) (t : w ≤ s') :
    w+h < min (m+s+s') (min (w-z+s') (min (2*w-z) (min (w+m+s) (2*w-zz)))) := by
  have x : h < m+s := b.leftBase.trans_le (max_le j.value (by linarith [j.nonneg]))
  exact lt_min (by linarith) (lt_min (by linarith [b.wz])
    (lt_min (by linarith [b.wz]) (lt_min (by linarith) (by linarith [b.wp]))))

#print axioms JetOrder.combine
#print axioms JetOrder.forced
#print axioms Budget.leftBase
#print axioms Budget.rightBase
#print axioms Budget.linear
#print axioms Budget.quadLeft
#print axioms Budget.quadRight
#print axioms Budget.quadLarge

end ThreeCubesResearch.IX.Apex
