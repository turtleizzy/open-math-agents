import Mathlib

/-! Rational arithmetic for the scaled interpolation argument at η = 981/2500. -/
namespace ThreeCubesResearch.IX.Wide

noncomputable section

def η : ℝ := 981/2500
def a : ℝ := 1519/2500
def L : ℝ := 269/981
def σ : ℝ := 443/1962
def τ : ℝ := 712/981
def U : ℝ := 289861/1490139
def c : ℝ := 981/1519
def W : ℝ := 289861/2835139
def ρmax : ℝ := 57037/496713
def Δ : ℝ := 118750/1490139
def κ : ℝ := 2835139/1490139
def χ : ℝ := 117/10000
def gain : ℝ := 5759/1090000

set_option maxHeartbeats 1000000

theorem parameters :
    a=1-η ∧ L=1/(2*η)-1 ∧ σ=1/2-L ∧ τ=1-L ∧ c=η/a ∧
    U=(η-L)/a ∧ W=(η-L)/(a/η-η) ∧ Δ=L-U ∧ ρmax=2*U-L ∧
    κ=(a/η-η)/a ∧ 1+2*L=a/η ∧ 1/2+L=(1+L)*a ∧ 1+2*σ=2*τ ∧
    κ=(2*L+a)/a ∧ gain=(3-1/η)*χ := by
  norm_num [η,a,L,σ,τ,c,U,W,Δ,ρmax,κ,χ,gain]

theorem margins :
    1/2+L+2*L/4 < 1 ∧ 0 < W ∧ W < 1/4 ∧
    6*σ+5*τ < 5 ∧ 4*U < 3*L ∧
    601*(σ+(a/η)*χ)+600*(τ+χ/η) < 600 ∧
    3*(U-gain/a) < 2*(L+gain) ∧
    2*σ*W < L-σ ∧ 1+2*U < 2*τ ∧ 1/2 < c ∧ c < 1 ∧
    (1+2*W)*ρmax/(2*c) < 108/1000 ∧ ρmax < 115/1000 ∧
    1+2*W < 1205/1000 ∧ 1-3*L < 1774/10000 := by
  norm_num [η,a,L,σ,τ,c,U,W,Δ,ρmax,κ,χ,gain]

/-- A cubic graph cannot meet the sharper coefficient bounds from
transporting it along the scaled bases. -/
theorem noCubic (z x y : ℝ) (hz : 0 ≤ z)
    (hx : x ≤ τ-z-gain) (hy : y ≤ U-c*z-gain/a)
    (hr : 2*(1-z) ≤ 2*x+3*y) : False := by
  unfold τ gain U c a at *
  linarith

/-- A nonzero second or third coefficient would have the indicated
archimedean upper bound after subtracting 1+w. -/
def H (w z t : ℝ) := max ((1+2*U)*w-z-c*t-Δ) (2*τ*w-c*z-t-Δ)

theorem base (w z t : ℝ) (hw : w ≤ W) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    H w z t < w-z ∨ H w z t < w-t := by
  unfold H W U c τ Δ at *
  rcases le_total z t with x|x
  · exact .inl (max_lt (by linarith) (by linarith))
  · exact .inr (max_lt (by linarith) (by linarith))

/-- The coarser bound uses σ for whichever side needs it. -/
theorem coarse (w z t : ℝ) (hw : w ≤ W) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    2*τ*w-z-t-(L-σ) < w-max z t := by
  unfold W τ L σ at *
  rcases le_total z t with x|x
  · rw [max_eq_right x]
    linarith
  · rw [max_eq_left x]
    linarith

#print axioms parameters
#print axioms margins
#print axioms noCubic
#print axioms base
#print axioms coarse

end

end ThreeCubesResearch.IX.Wide
