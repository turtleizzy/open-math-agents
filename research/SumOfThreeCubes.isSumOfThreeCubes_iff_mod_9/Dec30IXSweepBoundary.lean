import Dec30IXSweepLinear
import Dec30IXApexOrder

/-! Valuation estimates before imposing a restriction on the left denominator order. -/
namespace ThreeCubesResearch.IX.Sweep

open ThreeCubesResearch.IX.Apex (JetOrder Shear)

set_option maxHeartbeats 1100000

/-- Bounds that are available before any information on the left
denominator order s is fed back from an earlier change. -/
structure Edge (x : Node) (m : ℝ) : Prop where
  shared : Shared x.w x.g x.y x.l
  z0 : 0 ≤ x.z
  t0 : 0 ≤ x.t
  e0 : 0 ≤ x.e
  ep0 : 0 ≤ x.ep
  s0 : 0 ≤ x.s
  sp0 : 0 ≤ x.sp
  rp0 : 0 ≤ x.rp
  cost : x.z+x.e+x.t+x.ep-β x.w ≤ x.gap
  pole : gain*x.A-x.ep-x.t ≤ x.sp
  up : ξ-x.e ≤ m+x.s+x.z
  down : gain*x.A-x.ep ≤ m+x.sp-x.w+x.t
  multiplier : x.y=max 0 (x.w-m)

/-- The two p-adic expansions and the identity of the derivatives. -/
structure Jets (x : Node) (m n n' v v' : ℝ) : Prop where
  left : JetOrder (-x.z) m n x.s v
  right : JetOrder (2*x.w-x.t) (m+x.w) n' x.sp v'
  shear : Shear x.w m n n'
  value : v= -x.z+x.r-3*x.s
  value' : v'=2*x.w-x.t+x.rp-3*x.sp

/-- The price of a nonzero coefficient after the first derivative matches. -/
def Change (x : Node) (v v' : ℝ) : Prop :=
  v+x.s+x.sp ≤ -x.gap ∨
  v'+x.s+x.sp ≤ x.w-x.gap ∨
  (v'=x.w+v ∧
    v+min (x.w+x.s) (min (x.s+x.sp) (x.w+x.sp)) ≤ x.w-x.gap)

variable {x : Node} {m n n' v v' : ℝ}

theorem Edge.first (h : Edge x m) :
    -x.gap < x.w-x.t+x.s ∧ -x.gap < ξ-(x.z+x.e) ∧
    -x.gap < gain*x.A-x.ep-x.t+x.s ∧ -x.gap < -x.z+x.sp ∧
    -x.gap < m+x.sp := by
  obtain ⟨p,q,r⟩ := margins x.w h.shared.wlo h.shared.whi
  change β x.w < gain*x.A at r
  have u := h.shared.wlo
  have w0 : 0 ≤ x.w := by unfold ξ at u; linarith
  obtain ⟨_,z,t,e,ep,s,_,_,cost,pole,_,down,_⟩ := h
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem Edge.below (h : Edge x m) :
    x.t-x.gap < x.w ∧ x.t-x.gap < gain*x.A-x.ep ∧
    x.w-x.gap < m+x.sp := by
  obtain ⟨p,q,r⟩ := margins x.w h.shared.wlo h.shared.whi
  change β x.w < gain*x.A at r
  obtain ⟨_,z,t,e,ep,s,_,_,cost,pole,_,down,_⟩ := h
  exact ⟨by linarith,by linarith,by linarith⟩

theorem Edge.incoming (h : Edge x m) (j : Jets x m n n' v v')
    (ch : Change x v v') (u : x.sp=0) :
    IncomingUnit x ∧ 0 ≤ β x.w := by
  have A : -x.gap < -x.z := by linarith [h.first.2.2.2.1]
  have B : x.w-x.gap < m := by linarith [h.below.2.2]
  have C : x.w-x.gap < 2*x.w-x.t := by linarith [h.below.1]
  have d : 2*x.w-x.t ≤ m+x.w := by linarith [j.right.value]
  have f : 2*x.w-x.t ≤ n' := by
    have t := j.right.first
    rw [min_eq_left d] at t
    linarith
  have g : 2*x.w-x.t ≤ v' := by
    have t := j.right.second
    rw [min_eq_left f] at t
    linarith
  have D : -x.gap < n := by
    by_contra! r
    linarith [j.shear.right (show x.w+n < m by linarith)]
  have E := (lt_min A D).trans_le j.left.second
  have s := h.s0
  rcases ch with b|b|⟨e,b⟩
  · linarith
  · linarith
  have w0 : 0 ≤ x.w := by
    have y := h.shared.wlo
    unfold ξ at y
    linarith
  have hm : min x.s x.w ≤ x.w+x.s := (min_le_left _ _).trans (by linarith)
  rw [u,add_zero,add_zero,min_eq_right hm] at b
  have hv := j.value'
  have ht := h.cost
  have hs : x.s ≤ x.w := by
    by_contra! bad
    rw [min_eq_right bad.le] at b
    linarith [h.below.1,h.rp0]
  rw [min_eq_left hs] at b
  exact ⟨⟨u.le,by linarith,by linarith [j.value]⟩,
    by linarith [h.z0,h.e0,h.ep0,h.rp0]⟩

/-- A unit on entry forces a large denominator norm. -/
theorem unitHeight (un : IncomingUnit x) (hs : 0 ≤ x.s) (rp0 : 0 ≤ x.rp)
    (hw : x.w ≤ W) (hV : x.V ≤ σ) (hu : x.u ≤ U)
    (hv : x.vp ≤ σ*x.A-x.t)
    (hx : 1/2-x.gap ≤ x.V+x.up ∨ 1/2-x.gap ≤ x.vp+x.u) :
    L-x.t+x.rp ≤ x.up := by
  have t := un.cost
  unfold Node.A at hv
  unfold W σ U L at *
  rcases hx with a|a <;> linarith

/-- If the next outgoing order were at least ξ times its scale, the
two endpoint estimates on that same interval would conflict. -/
theorem capNext (hw : x.w ≤ W) (hj : 0 ≤ x.j) (eb : ℝ) (he : 0 ≤ eb)
    (hr : x.zb-x.rb=x.t-x.rp+4*x.j)
    (hb : 2*c*x.zb+x.rb ≤ ρmax*x.B)
    (hx : ξ*x.B-eb ≤ x.rb)
    (hu : L-x.t+x.rp-x.j ≤ U*x.B-c*x.zb-eb/a) : False := by
  simp only [Node.B,Node.A,ξ,a,c,L,U,W,ρmax] at *
  linarith

#print axioms Edge.first
#print axioms Edge.below
#print axioms Edge.incoming
#print axioms unitHeight
#print axioms capNext

end ThreeCubesResearch.IX.Sweep
