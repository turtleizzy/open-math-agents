import Mathlib

/-! Degree and size bounds at the threshold where local degree three first becomes possible. -/
namespace ThreeCubesResearch.IX.Transfer

noncomputable section

def ηstar : ℝ := Real.sqrt 46/2 - 3
def L (e : ℝ) := 1/(2*e)-1
def σ (e : ℝ) := 1/2-L e
def τ (e : ℝ) := 1-L e
def U (e : ℝ) := (e-L e)/(1-e)
def c (e : ℝ) := e/(1-e)
def W (e : ℝ) := (e-L e)/((1-e)/e-e)
def κ (e : ℝ) := ((1-e)/e-e)/(1-e)
def Δ (e : ℝ) := L e-U e
def ρmax (e : ℝ) := 2*U e-L e

set_option maxHeartbeats 1200000

theorem threshold :
    391/1000 < ηstar ∧ ηstar < 391165/1000000 ∧
    2*ηstar^2+12*ηstar = 5 := by
  unfold ηstar
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 46 by norm_num)
  have hp := Real.sqrt_nonneg 46
  have t : 6782/1000 < Real.sqrt 46 := by
    by_contra! u
    nlinarith
  have v : Real.sqrt 46 < 678233/100000 := by
    by_contra! u
    nlinarith
  exact ⟨by linarith,by linarith,by nlinarith⟩

variable {e : ℝ}

theorem degree (e₀ : 391/1000 ≤ e) (e₁ : e < ηstar) :
    3*U e < 2*L e := by
  obtain ⟨_,f,g⟩ := threshold
  have he : 0 < e := by linarith
  have ha : 0 < 1-e := by linarith
  have t : 2*e^2+12*e < 5 := by nlinarith
  unfold U L
  field_simp
  nlinarith

structure Range (e : ℝ) : Prop where
  ellLo : 2782/10000 < L e
  ellHi : L e < 279/1000
  sig : σ e < 222/1000
  tau : τ e < 722/1000
  u : U e < 186/1000
  cLo : 64/100 < c e
  cHi : c e < 65/100
  width : W e < 97/1000
  kappa : 191/100 < κ e
  delta : 92/1000 < Δ e
  rho : ρmax e < 93/1000
  content : (1+2*W e)*ρmax e/(2*c e) < 88/1000
  grid : 5*σ e+4*τ e < 4
  apex : 1/2+L e+2*L e/4 < 1

theorem bounds (e₀ : 391/1000 ≤ e) (e₁ : e < ηstar) : Range e := by
  obtain ⟨_,f,_⟩ := threshold
  have he : 0 < e := by linarith
  have ha : 0 < 1-e := by linarith
  have hl : 2782/10000 < L e := by
    unfold L
    field_simp
    linarith
  have hh : L e < 279/1000 := by
    unfold L
    field_simp
    linarith
  have hu : U e < 1856/10000 := by
    unfold U
    rw [div_lt_iff₀ ha]
    linarith
  have hc : 64/100 < c e := by unfold c; rw [lt_div_iff₀ ha]; linarith
  have hk : 191/100 < κ e := by
    unfold κ
    rw [lt_div_iff₀ ha]
    have hp : (1-e)/e > 1556/1000 := by rw [gt_iff_lt,lt_div_iff₀ he]; linarith
    linarith
  have hd : 0 < (1-e)/e-e := by
    unfold κ at hk
    rw [lt_div_iff₀ ha] at hk
    linarith
  have hw : W e < 97/1000 := by
    unfold W
    rw [div_lt_iff₀ hd]
    have hp : (1-e)/e > 15563/10000 := by rw [gt_iff_lt,lt_div_iff₀ he]; linarith
    linarith
  have hw' : 0 < W e := by
    unfold W
    exact div_pos (by linarith) hd
  have hr : ρmax e < 93/1000 := by unfold ρmax; linarith
  refine ⟨hl,hh,?_,?_,by linarith,hc,?_,hw,hk,?_,hr,?_,?_,?_⟩
  · unfold σ
    linarith
  · unfold τ
    linarith
  · unfold c
    rw [div_lt_iff₀ ha]
    linarith
  · unfold Δ
    linarith
  · rw [div_lt_iff₀ (show 0 < 2*c e by linarith)]
    nlinarith
  · unfold σ τ
    linarith
  · linarith

#print axioms threshold
#print axioms degree
#print axioms bounds

end

end ThreeCubesResearch.IX.Transfer
