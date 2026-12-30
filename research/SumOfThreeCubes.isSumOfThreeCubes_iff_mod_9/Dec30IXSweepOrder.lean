import Dec30IXSweepBoundary

/-! Orders at a changing quadratic, through the case of a nonzero second coefficient. -/
namespace ThreeCubesResearch.IX.Sweep

open ThreeCubesResearch.IX.Apex (JetOrder Shear)

set_option maxHeartbeats 1500000

variable {x : Node} {m n n' v v' : ℝ}

/-- After the interval argument controls the outgoing denominator order,
the first term of the second cross coefficient is too divisible. -/
structure Orders (x : Node) (m n v : ℝ) : Prop where
  value : -(x.z+x.e) ≤ m
  price : -x.gap < m
  first : -(x.z+x.e) ≤ n+x.s
  second : -(x.z+x.e) ≤ v+2*x.s
  high : -x.gap < v+x.s+x.sp

theorem Core.positive (h : Core x) : 0 < x.gap := by
  have hu := h.uh
  have hup := h.uph
  have hvp := h.vph
  have hw := h.whi
  rcases h.cross with b|b
  · simp only [Node.V,Node.A,U,W,σ,a,c] at b hup hw
    linarith [h.z0,h.e0,h.t0,h.ep0]
  · simp only [Node.A,U,W,σ,a,c] at hu hvp hw
    linarith [h.z0,h.e0,h.t0,h.ep0]

theorem Edge.order (core : Core x) (h : Edge x m) (j : Jets x m n n' v v')
    : Orders x m n v := by
  have hs := core.shi
  have b : -(x.z+x.e) ≤ m := by linarith [h.up]
  have c : -x.gap < m := by
    rcases lt_or_ge (β x.w) 0 with u|u
    · linarith [h.cost,h.t0,h.ep0]
    have p := (h.shared.large u).2
    have k := h.multiplier
    rw [k] at p
    have hm := (le_max_right _ _).trans_lt p
    linarith [core.positive]
  have a : -(x.z+x.e) ≤ min (-x.z) m := le_min (by linarith [h.e0]) b
  have e : x.w-x.gap < n'+x.sp := by
    apply lt_of_lt_of_le _ j.right.first
    exact lt_min (by linarith [h.below.1]) (by linarith)
  have f : -x.gap < n+x.sp := by
    by_contra! q
    linarith [j.shear.right (show x.w+n < m by linarith [h.below.2.2])]
  refine ⟨b,c,a.trans j.left.first,a.trans j.left.combine,?_⟩
  rcases min_le_iff.mp j.left.second with t|t
  · linarith [h.first.2.2.2.1]
  · linarith

theorem Edge.lowGamma (h : Edge x m) (hm : x.w-x.t ≤ m) : x.y ≤ x.t := by
  rw [h.multiplier]
  exact max_le h.t0 (by linarith)

theorem Edge.exactGamma (h : Edge x m) (hm : m < x.w-x.t) : x.y=x.w-m := by
  rw [h.multiplier,max_eq_right (by linarith [h.t0])]

theorem Edge.strictBound (h : Edge x m) (j : Jets x m n n' v v')
    (o : Orders x m n v) (hm : m < x.w-x.t) (ne : x.sp ≠ x.w) :
    x.y ≤ x.z+x.e+x.s := by
  have k := j.right.firstEq (show m+x.w < 2*x.w-x.t by linarith)
  have u : x.w+n ≤ m := by
    by_contra! r
    exact ne (by linarith [j.shear.left r])
  linarith [h.exactGamma hm,o.first]

theorem Edge.literal (h : Edge x m) (j : Jets x m n n' v v')
    (lo : v'+x.s+x.sp ≤ x.w-x.gap) :
    n'=v'+x.sp ∧ n'+x.s ≤ x.w-x.gap := by
  have t : n' < 2*x.w-x.t := by
    by_contra! r
    have u := j.right.second
    rw [min_eq_left r] at u
    linarith [h.below.1,h.s0]
  have d := (j.right.secondEq t).symm
  exact ⟨d,by linarith⟩

theorem Edge.literalSecond (h : Edge x m) (j : Jets x m n n' v v')
    (lo : v'+x.s+x.sp ≤ x.w-x.gap) (hm : m < x.w-x.t)
    (sw : x.sp=x.w) : Second x := by
  have e := h.exactGamma hm
  have p := j.right.firstEq (show m+x.w < 2*x.w-x.t by linarith)
  obtain ⟨t,r⟩ := h.literal j lo
  exact ⟨sw,by linarith [j.value'],by linarith⟩

theorem Edge.literalForced (h : Edge x m) (j : Jets x m n n' v v')
    (o : Orders x m n v) (lo : v'+x.s+x.sp ≤ x.w-x.gap)
    (weak : β x.w < 0) : Second x := by
  obtain ⟨_,r⟩ := h.literal j lo
  have q : m < x.w+n := by
    by_contra! b
    have t := j.shear.low
    rw [min_eq_right b] at t
    linarith [o.first,h.cost,h.t0,h.ep0]
  have p := j.shear.left q
  have hm : m < x.w-x.t := by linarith [h.cost,h.z0,h.e0,h.ep0,h.s0]
  have d := j.right.firstEq (show m+x.w < 2*x.w-x.t by linarith)
  exact h.literalSecond j lo hm (by linarith)

theorem Edge.literalCases (h : Edge x m) (j : Jets x m n n' v v')
    (o : Orders x m n v) (lo : v'+x.s+x.sp ≤ x.w-x.gap) :
    Second x ∨ General x := by
  by_cases h2 : Second x
  · exact .inl h2
  right
  constructor
  · rcases lt_or_ge m (x.w-x.t) with t|t
    · exact .inr (h.strictBound j o t (fun u => h2 (h.literalSecond j lo t u)))
    · exact .inl (h.lowGamma t)
  obtain ⟨_,r⟩ := h.literal j lo
  rcases min_le_iff.mp j.shear.low with e|e
  · right; left
    have b := le_max_right 0 (x.w-m)
    linarith [h.multiplier,h.s0,o.value]
  · left
    linarith [o.first,h.s0]

#print axioms Core.positive
#print axioms Edge.order
#print axioms Edge.lowGamma
#print axioms Edge.exactGamma
#print axioms Edge.strictBound
#print axioms Edge.literal
#print axioms Edge.literalSecond
#print axioms Edge.literalForced
#print axioms Edge.literalCases

end ThreeCubesResearch.IX.Sweep
