import Mathlib

/-! Parameters and exponent hypotheses for the quadratic graph comparison at η = 1969/5000. -/
namespace ThreeCubesResearch.IX.Sweep

noncomputable section

def η : ℝ := 1969/5000
def a : ℝ := 3031/5000
def L : ℝ := 531/1969
def σ : ℝ := 907/3938
def τ : ℝ := 1438/1969
def c : ℝ := 1969/3031
def U : ℝ := 1221961/5968039
def ξ : ℝ := 189/10000
def gain : ℝ := 171423/19690000
def κ : ℝ := 11278039/5968039
def W : ℝ := 1221961/11278039
def ρmax : ℝ := 834461/5968039
def Δ : ℝ := 387500/5968039
def β (w : ℝ) := 2*σ*w-(L-σ)

set_option maxHeartbeats 1200000

theorem parameters :
    a=1-η ∧ L=1/(2*η)-1 ∧ σ=1/2-L ∧ τ=1-L ∧ c=η/a ∧
    U=(η-L)/a ∧ 1+2*L=a/η ∧ 1/2+L=(1+L)*a ∧
    gain=(1-2*L)*ξ ∧ κ=(a/η-η)/a ∧ W=U/κ ∧ ρmax=2*U-L ∧
    Δ=L-U ∧ 2*σ*W < Δ ∧ 1/2+L+2*L/4 < 1 ∧ W < 1/4 := by
  norm_num [η,a,L,σ,τ,c,U,ξ,gain,κ,W,ρmax,Δ]

/-- The upward and downward families overlap with a strict margin. -/
theorem radii (x : ℝ) (hx : x = 1965/100000) :
    8193*(σ+x)+8192*(τ+2*x) < 8192*(1+x) ∧
    8193*(σ+2*L*ξ)+8192*(τ+2*L*ξ) < 8192*(1-ξ) ∧
    ξ < x ∧ ξ*(1+2*x) < x ∧ σ+x < L-x ∧ σ+2*L*ξ < L-(a/η)*ξ := by
  subst x
  norm_num [a,η,σ,τ,L,ξ]

theorem margins (w : ℝ) (lo : ξ ≤ w) (hi : w ≤ W) :
    β w < w ∧ β w < ξ ∧ β w < gain*(1+2*w) := by
  unfold β σ L ξ gain W at *
  constructor
  · linarith
  exact ⟨by linarith,by linarith⟩

/-- One point in the space of limiting exponents.
The suffix p refers to the right side of the change.
The suffix b refers to the end of the following interval. -/
structure Node where
  w : ℝ
  z : ℝ
  t : ℝ
  s : ℝ
  sp : ℝ
  r : ℝ
  rp : ℝ
  g : ℝ
  y : ℝ
  l : ℝ
  u : ℝ
  up : ℝ
  vp : ℝ
  e : ℝ
  ep : ℝ
  gap : ℝ
  j : ℝ
  q : ℝ
  zb : ℝ
  rb : ℝ

def Node.A (x : Node) := 1+2*x.w
def Node.B (x : Node) := x.A+2*x.j
def Node.V (x : Node) := σ-x.z-x.e

structure Core (x : Node) : Prop where
  wlo : ξ ≤ x.w
  whi : x.w ≤ W
  z0 : 0 ≤ x.z
  t0 : 0 ≤ x.t
  s0 : 0 ≤ x.s
  shi : x.s ≤ ξ
  sp0 : 0 ≤ x.sp
  r0 : 0 ≤ x.r
  rp0 : 0 ≤ x.rp
  g0 : 0 ≤ x.g
  y0 : 0 ≤ x.y
  e0 : 0 ≤ x.e
  ep0 : 0 ≤ x.ep
  price : a-1/2+a*x.w-η*x.g-a*x.y ≤ x.l
  cap : x.g+κ*x.w+c*x.y ≤ U
  leftLoss : x.y ≤ x.w+x.z+x.e+x.s-ξ
  rightLoss : x.y+gain*x.A ≤ x.ep+x.t+x.sp
  uh : x.u ≤ U-c*x.z-x.e/a
  uph : x.up ≤ U*x.A-c*x.t-x.ep/a
  up0 : x.up ≤ σ*x.A-x.t-x.ep
  vph : x.vp ≤ σ*x.A-x.t-x.ep
  rightRes : x.A/2-x.t+x.rp ≤ x.vp+2*x.up
  dp : x.g+x.sp ≤ x.up
  dpv : x.g+x.sp+x.l ≤ x.vp
  uv : x.u ≤ x.V
  leftRes : L+x.r+x.e ≤ 2*x.u
  dv : x.g+x.s+x.l ≤ x.V
  apex : x.g+x.y+x.l+2*L*x.w ≤ σ
  cross : 1/2-x.gap ≤ x.V+x.up ∨ 1/2-x.gap ≤ x.vp+x.u
  estimates :
    x.A/2-x.t+x.rp-x.g-x.sp-x.up ≤ x.vp ∨
    x.A/2-x.t+x.rp-x.g-x.sp-x.up ≤ x.l+x.up
  leftCol : x.s ≤ x.r ∨ ξ-x.e ≤ x.r
  rightCol : x.sp ≤ x.rp ∨ gain*x.A-x.ep ≤ x.rp

structure Second (x : Node) : Prop where
  sw : x.sp=x.w
  rp : x.rp=x.w-x.y+x.t
  cost : x.gap+x.s ≤ x.y

structure Third (x : Node) : Prop where
  sw : x.sp ≤ x.w
  curve : 3*(x.sp-x.s)=x.w+x.z-x.t+x.rp-x.r
  cost : x.gap ≤ x.w+x.z-x.r+2*x.s-x.sp
  cases :
    (x.y ≤ x.t ∧ 2*x.w-x.t ≤ x.w-x.z+x.r-3*x.s+2*x.sp) ∨
    (x.t ≤ x.y ∧ -x.z+x.r-3*x.s+2*x.sp=x.w-x.y ∧ x.y ≤ x.z+x.e+x.s)

structure General (x : Node) : Prop where
  y : x.y ≤ x.t ∨ x.y ≤ x.z+x.e+x.s
  cost : x.gap ≤ x.z+x.e+x.s ∨ 2*x.gap ≤ x.w+x.z+x.e+x.y ∨
    2*x.gap ≤ x.w+x.z+x.e+x.t

structure IncomingUnit (x : Node) : Prop where
  sp : x.sp ≤ 0
  cost : x.gap+x.rp+x.s ≤ x.t
  curve : x.t-x.rp=x.w+x.z-x.r+3*x.s

structure Interval (x : Node) (b : ℝ) : Prop where
  j0 : 0 ≤ x.j
  ub : x.up+x.j-x.q ≤ U*x.B
  vb : x.vp+x.j-x.q ≤ σ*x.B
  angle :
    (x.up+x.l ≤ x.vp+x.j ∧ x.l+x.u ≤ x.V+x.j) ∨
    (x.up+x.l ≤ x.vp+x.j ∧ 2*x.l+x.u+x.up ≤ x.V+x.vp+x.j) ∨
    b*x.B+x.up ≤ x.vp+x.j

structure Content (x : Node) : Prop where
  q0 : 0 ≤ x.q
  q2 : x.q ≤ 2*x.j
  zb0 : 0 ≤ x.zb
  rb0 : 0 ≤ x.rb
  res : 2*c*x.zb+x.rb ≤ ρmax*x.B
  shift : x.rb-x.zb=x.rp-x.t+2*x.j-3*x.q
  drop : x.q ≤ x.rp ∨ x.zb=x.t+x.q+2*x.j-x.rp

#print axioms parameters
#print axioms radii
#print axioms margins

end

end ThreeCubesResearch.IX.Sweep
