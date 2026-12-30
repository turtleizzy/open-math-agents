import Dec30IXSweepOrder

/-! The curvature equality and the remaining alternative for the last coefficient. -/
namespace ThreeCubesResearch.IX.Sweep

set_option maxHeartbeats 1800000

variable {x : Node} {m n n' v v' : ℝ}

structure Last (x : Node) (v v' : ℝ) : Prop where
  curve : v'=x.w+v
  cost : v+x.s+min x.w x.sp ≤ x.w-x.gap

theorem Core.last (core : Core x) (c : v'=x.w+v)
    (b : v+min (x.w+x.s) (min (x.s+x.sp) (x.w+x.sp)) ≤ x.w-x.gap) :
    Last x v v' := by
  have t := core.shi.trans core.wlo
  rw [min_eq_left (show x.s+x.sp ≤ x.w+x.sp by linarith),
      add_comm x.w x.s,min_add_add_left] at b
  exact ⟨c,by linarith⟩

theorem Edge.lastBound (h : Edge x m) (core : Core x)
    (j : Jets x m n n' v v') (o : Orders x m n v)
    (k : Last x v v') (hm : m < x.w-x.t) : x.y ≤ x.z+x.e+x.s := by
  by_cases t : x.sp=x.w
  · have u := j.right.forced (show m+x.w < 2*x.w-x.t by linarith)
    linarith [k.curve,h.exactGamma hm,o.second,core.shi,core.wlo]
  exact h.strictBound j o hm t

theorem Edge.lastGeneral (h : Edge x m) (core : Core x)
    (j : Jets x m n n' v v') (o : Orders x m n v)
    (k : Last x v v') : General x := by
  constructor
  · rcases lt_or_ge m (x.w-x.t) with t|t
    · exact .inr (h.lastBound core j o k t)
    · exact .inl (h.lowGamma t)
  have f := k.cost
  rcases le_total x.w x.sp with p|p
  · rw [min_eq_left p] at f
    left
    linarith [o.second]
  rw [min_eq_right p] at f
  right
  rcases min_le_iff.mp j.right.combine with q|q
  · exact .inr (by linarith [o.second,k.curve])
  exact .inl (by linarith [o.second,k.curve,h.multiplier,le_max_right 0 (x.w-m)])

theorem Edge.lastThird (h : Edge x m) (core : Core x)
    (j : Jets x m n n' v v') (o : Orders x m n v)
    (k : Last x v v') (weak : β x.w < 0) : Third x := by
  have f := k.cost
  have c := k.curve
  have u : x.sp ≤ x.w := by
    by_contra! b
    rw [min_eq_left b.le] at f
    have p : n < -x.z := by
      by_contra! a
      have t := j.left.second
      rw [min_eq_left a] at t
      linarith [h.cost,h.e0,h.t0,h.ep0]
    have r := j.left.secondEq p
    rcases lt_or_ge (x.w+n) m with a|a
    · have l := j.shear.right a
      have np : n' < 2*x.w-x.t := by linarith [h.below.1]
      have q := j.right.secondEq np
      linarith [core.shi,core.wlo]
    have mh : m+x.w < 2*x.w-x.t := by linarith [h.cost,h.z0,h.e0,h.ep0]
    have t := j.shear.low
    rw [min_eq_left a] at t
    linarith [j.right.firstEq mh]
  rw [min_eq_right u] at f
  refine ⟨u,by linarith [j.value,j.value'],by linarith [j.value],?_⟩
  rcases lt_or_ge m (x.w-x.t) with t|t
  · have r := h.lastBound core j o k t
    have q := j.right.forced (show m+x.w < 2*x.w-x.t by linarith)
    have a := h.exactGamma t
    exact .inr ⟨by linarith,by linarith [j.value],r⟩
  have q := j.right.combine
  rw [min_eq_left (show 2*x.w-x.t ≤ m+x.w by linarith)] at q
  exact .inl ⟨h.lowGamma t,by linarith [j.value]⟩

/-- The two orders of vanishing at a quadratic change give the two
lists of linear alternatives used by the interval argument. -/
theorem Edge.branches (h : Edge x m) (core : Core x)
    (j : Jets x m n n' v v') (c : Change x v v') :
    (Second x ∨ General x) ∧ (β x.w < 0 → Second x ∨ Third x) := by
  have o := Edge.order core h j
  rcases c with b|b|⟨d,b⟩
  · linarith [o.high]
  · exact ⟨h.literalCases j o b,fun w => .inl (h.literalForced j o b w)⟩
  have k := core.last d b
  exact ⟨.inr (h.lastGeneral core j o k),fun w => .inr (h.lastThird core j o k w)⟩

#print axioms Core.last
#print axioms Edge.lastBound
#print axioms Edge.lastGeneral
#print axioms Edge.lastThird
#print axioms Edge.branches

end ThreeCubesResearch.IX.Sweep
