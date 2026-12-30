import Mathlib

/-! A two-direction estimate on the degrees at a balanced power. This file checks the exponent comparisons only. -/
namespace ThreeCubesResearch.IX.Polar

noncomputable section

def η : ℝ := 3941/10000
def a : ℝ := 6059/10000
def L : ℝ := 1059/3941
def σ : ℝ := 1823/7882
def τ : ℝ := 2882/3941
def c : ℝ := 3941/6059
def U : ℝ := 4941481/23878519
def ξ : ℝ := 9/500
def gain : ℝ := 16407/1970500

set_option maxHeartbeats 1200000

theorem parameters :
    a=1-η ∧ L=1/(2*η)-1 ∧ σ=1/2-L ∧ τ=1-L ∧ c=η/a ∧
    U=(η-L)/a ∧ 1+2*L=a/η ∧ 1/2+L=(1+L)*a ∧
    gain=(1-2*L)*ξ ∧ 0 < U ∧ U < L ∧ 0 < gain ∧ gain < ξ ∧
    0 < 3*c/2 ∧ 3*c/2 < 1 := by
  norm_num [η,a,L,σ,τ,c,U,ξ,gain]

theorem determinant :
    4097*(σ+ξ)+4096*(τ+2*ξ) < 4096*(1+ξ) ∧
    4097*(σ+2*L*ξ)+4096*(τ+2*L*ξ) < 4096*(1-ξ) ∧
    σ+ξ < L-ξ ∧ σ+2*L*ξ < L-(a/η)*ξ ∧
    1/2+L < 1 ∧ 1/2+L-(a/η)*ξ < 1-ξ := by
  norm_num [a,η,σ,τ,L,ξ]

/-- The four lower bounds come from the denominator and the residual
in the upward and downward frames. All exponents are on the initial scale. -/
structure Shift (d z e x y f g : ℝ) : Prop where
  denomUp : (d-2)*ξ-x ≤ z+e
  denomDown : (d-1-2*L)*ξ-y ≤ z+e
  residualUp : (d-1)*ξ-f ≤ e
  residualDown : (d-1-2*L)*ξ-g ≤ e

variable {d z e x y f g ρ : ℝ}

theorem Shift.saving (h : Shift d z e x y f g) (hd : 3 ≤ d) (hz : 0 ≤ z)
    (hx : x ≤ 0 ∨ y ≤ (d-2)*ξ)
    (hf : 0 < z → f ≤ ξ ∨ g ≤ (d-2)*ξ) : gain ≤ e := by
  obtain ⟨hx₁,hy₁,hf₁,hg₁⟩ := h
  unfold ξ gain L at *
  rcases hz.eq_or_lt with u|u
  · rcases hx with v|v <;> linarith
  · rcases hf u with v|v <;> linarith

theorem Shift.columns (h : Shift d z e x y f g) (hd : 3 ≤ d) (hz : 0 ≤ z)
    (hr : min x f + min y g ≤ ρ) :
    (3-2*L)*ξ - 2*(z+e) ≤ ρ := by
  obtain ⟨hx,hy,hf,hg⟩ := h
  have a1 : ξ-(z+e) ≤ min x f := by
    apply le_min <;> unfold ξ at * <;> linarith
  have a2 : (2-2*L)*ξ-(z+e) ≤ min y g := by
    apply le_min <;> unfold ξ at * <;> linarith
  linarith

/-- Consequence of the ordinary upper and lower estimates on the resultant
when the degree is at least three. -/
theorem cubic (u v : ℝ) (hd : 3 ≤ d) (hz : 0 ≤ z) (he : 0 ≤ e)
    (hv : v ≤ τ-z-e) (hu : u ≤ U-c*z-e/a)
    (hr : (d-1)*(1-z)+ρ ≤ (d-1)*v+d*u) :
    2*(L+e)+ρ ≤ 3*(U-c*z-e/a) := by
  have h1 : (d-1)*v ≤ (d-1)*(τ-z-e) :=
    mul_le_mul_of_nonneg_left hv (by linarith)
  have h2 : d*u ≤ d*(U-c*z-e/a) := mul_le_mul_of_nonneg_left hu (by linarith)
  have h3 : 0 ≤ L+e-(U-c*z-e/a) := by
    unfold L U c a
    linarith
  have h4 := mul_nonneg (show 0 ≤ d-3 by linarith) h3
  have h5 : τ=1-L := by norm_num [τ,L]
  rw [h5] at h1
  linarith

theorem noHighDegree (u v : ℝ) (hd : 3 ≤ d) (hz : 0 ≤ z)
    (sh : Shift d z e x y f g) (hx : x ≤ 0 ∨ y ≤ (d-2)*ξ)
    (hf : 0 < z → f ≤ ξ ∨ g ≤ (d-2)*ξ)
    (hr0 : 0 ≤ ρ) (hcol : min x f + min y g ≤ ρ)
    (hv : v ≤ τ-z-e) (hu : u ≤ U-c*z-e/a)
    (hr : (d-1)*(1-z)+ρ ≤ (d-1)*v+d*u) : False := by
  have he := sh.saving hd hz hx hf
  have hc := sh.columns hd hz hcol
  have hb := cubic u v hd hz (by unfold gain at he; linarith) hv hu hr
  unfold gain at he
  unfold ξ L at hc
  unfold L U c a at hb
  linarith

#print axioms parameters
#print axioms determinant
#print axioms Shift.saving
#print axioms Shift.columns
#print axioms cubic
#print axioms noHighDegree

end

end ThreeCubesResearch.IX.Polar
