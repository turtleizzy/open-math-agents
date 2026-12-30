import Mathlib

/-! Power bounds in the enhanced one-prime argument at η = 39/100. -/
namespace ThreeCubesResearch.IX.Apex

noncomputable section

def η : ℝ := 39/100
def a : ℝ := 61/100
def L : ℝ := 11/39
def σ : ℝ := 17/78
def τ : ℝ := 28/39
def c : ℝ := 39/61
def U : ℝ := 421/2379
def W : ℝ := 421/4579
def Δ : ℝ := 250/2379
def ρmax : ℝ := 57/793
def Zmax : ℝ := 19/338
def Zplus : ℝ := 417/6266
def κ : ℝ := 4579/2379
def Γ (w : ℝ) : ℝ := 421/1521 - (4579/1521)*w

set_option maxHeartbeats 1000000

theorem parameters (w : ℝ) :
    a=1-η ∧ L=1/(2*η)-1 ∧ σ=1/2-L ∧ τ=1-L ∧ c=η/a ∧
    U=(η-L)/a ∧ W=(η-L)/(a/η-η) ∧ Δ=L-U ∧ ρmax=2*U-L ∧
    Zmax=ρmax/(2*c) ∧ Zplus=(1+2*W)*Zmax ∧ κ=(a/η-η)/a ∧
    1+2*L=a/η ∧ 1/2+L=(1+L)*a ∧ 1+2*σ=2*τ ∧ κ=(2*L+a)/a ∧
    Γ w = (U-κ*w)/c := by
  norm_num [η,a,L,σ,τ,c,U,W,Δ,ρmax,Zmax,Zplus,κ,Γ]
  ring

theorem margins :
    1/2+L+2*L/4 < 1 ∧ 2*L < κ ∧ 0 < W ∧ W < 1/4 ∧
    5*σ+4*τ < 4 ∧ σ+τ < 1 ∧ 3*U < 2*L ∧ ρmax > Zplus ∧
    1+2*τ > 2+2*U ∧ 2*U*W+(1-c)*Zplus < Δ ∧
    (2*τ-1)*W < L-σ ∧ (2*τ-1/2)*W < Δ ∧ 2*τ*ρmax < Δ ∧
    2*τ*U/(κ+c) < Δ ∧ (1-c)*U/c < Δ := by
  norm_num [L,σ,τ,c,U,W,Δ,ρmax,Zplus,κ]

def height (w z zz : ℝ) : ℝ :=
  max ((1+2*U)*w-z-c*zz-Δ)
      (min (2*τ*w-c*z-zz-Δ) (2*τ*w-z-zz-(L-σ)))

/-- The lower bounds which the exponent of a nonzero coefficient
would have to satisfy simultaneously. -/
structure Budget (w z zz m h : ℝ) : Prop where
  wz : h < w-z
  wp : h < w-zz
  mean : h < (w-z-zz)/2
  left : h < (max (-z) m-z)/2
  right : h < (max (-zz) m-zz)/2
  small : w ≤ ρmax-2*c*z → h < -z

variable {w z zz m : ℝ}

theorem compare (w₀ : 0 ≤ w) (w₁ : w ≤ W) (z₀ : 0 ≤ z) (p₀ : 0 ≤ zz)
    (p₁ : zz ≤ Zplus) (hm : w-Γ w ≤ m) :
    Budget w z zz m (height w z zz) := by
  have hl : height w z zz ≤ 2*τ*w-c*z-Δ := by
    unfold height
    apply max_le
    · unfold U c τ
      linarith
    · exact le_trans (min_le_left _ _) (by unfold c; linarith)
  have hr : height w z zz ≤ 2*τ*w-c*zz-Δ := by
    unfold height
    apply max_le
    · unfold U τ
      linarith
    · exact le_trans (min_le_left _ _) (by unfold c; linarith)
  have hh : ∀ x : ℝ, 0 ≤ x → 2*τ*w-c*x-Δ < (max (-x) m-x)/2 := by
    intro x hx
    have t : 2*τ*w+(1-c)*x-Δ < (max (-x) m+x)/2 := by
      unfold Γ at hm
      unfold τ c Δ
      linarith [le_max_left (-x) m,le_max_right (-x) m]
    linarith
  refine ⟨?_,?_,?_,hl.trans_lt (hh _ z₀),hr.trans_lt (hh _ p₀),?_⟩
  · unfold height U c Δ L σ τ
    unfold W at w₁
    exact max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  · unfold height U c Δ L σ τ
    unfold W at w₁
    unfold Zplus at p₁
    exact max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  · unfold height U c Δ L σ τ
    unfold W at w₁
    exact max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  · intro t
    apply lt_of_le_of_lt hl
    unfold ρmax c at t
    unfold τ c Δ
    linarith

#print axioms parameters
#print axioms margins
#print axioms compare

end

end ThreeCubesResearch.IX.Apex
