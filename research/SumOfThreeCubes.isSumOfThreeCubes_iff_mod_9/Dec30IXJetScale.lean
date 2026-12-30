import Mathlib

/-! Exact margins in the prime-power gap argument at η = 97/250. -/
namespace ThreeCubesResearch.IX.Jet

noncomputable section

def η : ℝ := 97/250
def a : ℝ := 153/250
def L : ℝ := 28/97
def σ : ℝ := 41/194
def τ : ℝ := 69/97
def c : ℝ := 97/153
def U : ℝ := 803/4947
def W : ℝ := 2409/28841
def Δ : ℝ := 625/4947
def ρmax : ℝ := 178/4947
def Zmax : ℝ := 267/9409
def Zplus : ℝ := 92649/2797577
def κ : ℝ := 28841/14841

set_option maxHeartbeats 1000000

theorem parameters :
    a=1-η ∧ L=1/(2*η)-1 ∧ σ=1/2-L ∧ τ=1-L ∧ c=η/a ∧
    U=(η-L)/a ∧ W=(η-L)/(a/η-η) ∧ Δ=L-U ∧ ρmax=2*U-L ∧
    Zmax=ρmax/(2*c) ∧ Zplus=(1+2*W)*Zmax ∧ κ=(a/η-η)/a ∧
    1+2*L=a/η ∧ 1/2+L=(1+L)*a ∧ 1+2*σ=2*τ ∧ κ=(2*L+a)/a := by
  norm_num [η,a,L,σ,τ,c,U,W,Δ,ρmax,Zmax,Zplus,κ]

theorem margins :
    1/2+L+2*L/4 < 1 ∧ 2*L < κ ∧ 0 < W ∧ W < 1/4 ∧
    4*σ+3*τ < 3 ∧ σ+τ < 1 ∧ 3*U < 2*L ∧ ρmax > Zplus ∧
    1+2*τ > 2+2*U ∧
    (1+2*U)*W+(1-c)*Zplus < Δ ∧ 2*τ*W < Δ ∧
    (1+2*τ)*ρmax+(1-c)*Zplus < Δ ∧
    (2*τ-1)*W < L-σ ∧ 2*τ*ρmax < L-σ ∧
    τ/L*ρmax < Δ ∧ (1-c)/(2*c-1)*ρmax < Δ := by
  norm_num [L,σ,τ,c,U,W,Δ,ρmax,Zplus,κ]

def upperA (d w z zz : ℝ) : ℝ := 1-Δ+(d+2*U)*w-z-c*zz
def upperD (d w z zz : ℝ) : ℝ := 1-Δ+(d-1+2*τ)*w-c*z-zz
def upperAlt (d w z zz : ℝ) : ℝ := 1-(L-σ)+(d-1+2*τ)*w-z-zz

variable {w z zz : ℝ}

/-- Both product bounds are strictly below the valuation of the first
cross coefficient. Only the right end needs a quadratic law. -/
theorem first (d : ℝ) (hw : w ≤ W) (hz : 0 ≤ z)
    (hz' : 0 ≤ zz) (hm' : zz ≤ Zplus) :
    max (upperA d w z zz) (upperAlt d w z zz) < 1+d*w-max z zz := by
  unfold upperA upperAlt Δ L σ τ c U
  unfold W at hw
  unfold Zplus at hm'
  rw [max_lt_iff]
  rcases le_total z zz with t|t
  · rw [max_eq_right t]
    constructor <;> linarith
  · rw [max_eq_left t]
    constructor <;> linarith

/-- An edge with a linear left endpoint cannot have a nonzero
second coefficient at the indicated valuation. -/
theorem mixed (hw : w ≤ W) (hz : 0 ≤ z) (hz' : 0 ≤ zz) (hm' : zz ≤ Zplus) :
    max (upperA 1 w z zz) (min (upperD 1 w z zz) (upperAlt 1 w z zz))
       < min (1-zz) (1+w-z) := by
  have t := first 1 hw hz hz' hm'
  unfold upperA upperD upperAlt Δ L σ τ c U at *
  unfold W at hw
  unfold Zplus at hm'
  apply lt_min
  · exact max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  · exact (max_le_max le_rfl (min_le_right _ _)).trans_lt (by
      linarith [le_max_left z zz])

theorem smallMixed (hw : w ≤ ρmax) (hz : 0 ≤ z) (hz' : 0 ≤ zz) (hm' : zz ≤ Zplus) :
    max (upperA 1 w z zz) (upperAlt 1 w z zz) < 1-max z zz := by
  unfold upperA upperAlt Δ L σ τ c U
  unfold ρmax at hw
  unfold Zplus at hm'
  rw [max_lt_iff]
  rcases le_total z zz with t|t
  · rw [max_eq_right t]
    constructor <;> linarith
  · rw [max_eq_left t]
    constructor <;> linarith

theorem smallQuad (hw : w ≤ ρmax) (hz : 0 ≤ z) (hz' : 0 ≤ zz)
    (hm : z ≤ Zmax) (hm' : zz ≤ Zplus) :
    max (upperA 2 w z zz) (upperD 2 w z zz) < 1-max z zz := by
  unfold upperA upperD Δ τ c U
  unfold ρmax at hw
  unfold Zmax at hm
  unfold Zplus at hm'
  rw [max_lt_iff]
  rcases le_total z zz with t|t
  · rw [max_eq_right t]
    constructor <;> linarith
  · rw [max_eq_left t]
    constructor <;> linarith

/-- This controls the last two coefficients when the left denominator
valuation is small or when the right valuation loss is larger. -/
theorem quad (hw : w ≤ W) (hz : 0 ≤ z) (hz' : 0 ≤ zz) (hm' : zz ≤ Zplus)
    (ha : z ≤ zz ∨ 2*L*w+(2*c-1)*z ≤ ρmax) :
    max (upperA 2 w z zz) (upperD 2 w z zz) < 1+w-max z zz := by
  unfold upperA upperD Δ τ c U
  unfold W at hw
  unfold Zplus at hm'
  rw [max_lt_iff]
  rcases le_total z zz with t|t
  · rw [max_eq_right t]
    constructor <;> linarith
  · rw [max_eq_left t]
    unfold L c ρmax at ha
    rcases ha with h|h <;> constructor <;> linarith

theorem quadAlt (hw : w ≤ W) (hz : 0 ≤ z) (hz' : 0 ≤ zz) (hm' : zz ≤ Zplus) :
    upperA 2 w z zz < 1+w-max z zz ∧ upperD 2 w z zz < 1+w-zz := by
  unfold upperA upperD Δ τ c U
  unfold W at hw
  unfold Zplus at hm'
  rcases le_total z zz with t|t
  · rw [max_eq_right t]
    constructor <;> linarith
  · rw [max_eq_left t]
    constructor <;> linarith

#print axioms parameters
#print axioms margins
#print axioms first
#print axioms mixed
#print axioms smallMixed
#print axioms smallQuad
#print axioms quad
#print axioms quadAlt

end

end ThreeCubesResearch.IX.Jet
