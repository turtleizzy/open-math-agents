import Mathlib

/-! Normalized budgets for centered-row leading cancellation. -/
namespace ThreeCubesResearch.IX.LossRange

variable {z d x p q j i h c W s t u v β ρ I B L G b s₀ t₀ : ℝ}

/-- The upper bounds include all possible losses on the rational cubic. -/
theorem budgets
    (hw : 2 ≤ W) (hz : z=W-2) (hx : 0 ≤ x) (hi : 0 ≤ i)
    (hh : i ≤ h) (hd : 0 ≤ d) (hc : 2*I ≤ c) (hI : I=i*W)
    (hbd : (3*W+1)*x+14*I+4*h+2*d ≤ 3*(1-z))
    (hB : B=(1+x)*W/2) (hL : B+L=W) (hb : b=(3+x)/2)
    (hβ : W-B/2+3*I/2+d/2-b/2 ≤ β)
    (hs : 3*s ≤ W+B-d+2*ρ) (ht : 3*t ≤ W+B-d+2*ρ)
    (hwg : 3-i ≤ s+t)
    (hV : v ≤ B-d+i-max 0 (ρ-z))
    (hV' : v ≤ L-c+z-min ρ β) (hv : 0 ≤ v) :
    v ≤ 1/4+9*z/4-x/4-13*i/4-d/2 ∧
    v+i ≤ 3/2-4*d/3 ∧ (z ≤ 4/5 → s < 3-i ∧ t < 3-i) := by
  have hI' : 2*i ≤ I := by linarith only [hI,mul_le_mul_of_nonneg_left hw hi]
  have hBx : W/2+x ≤ B := by linarith only [hB,mul_le_mul_of_nonneg_left hw hx]
  have hB' : B ≤ 3/2-(x+14*I+4*h+2*d)/6 := by linarith only [hbd,hB,hz]
  have hV₁ := le_max_left 0 (ρ-z)
  have hV₂ := le_max_right 0 (ρ-z)
  refine ⟨?_,?_,?_⟩
  · rcases le_total ρ β with h|h
    · rw [min_eq_left h] at hV'
      linarith
    rw [min_eq_right h] at hV'
    linarith
  · linarith
  intro h
  constructor <;> linarith

theorem range
    (hd : 0 ≤ d) (hi : 0 ≤ i)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu1 : u ≤ 1/4+9*z/4-13*i/4-d/2)
    (hv1 : v ≤ 1/4+9*z/4-13*i/4-d/2)
    (hu2 : u+i ≤ 3/2-4*d/3) (hv2 : v+i ≤ 3/2-4*d/3)
    (hq : q=(u+v)/2) (hp : p=q+i/2)
    (hj : j=(v-u)/2) (hs : s₀=(3-i)/2+j) (ht : t₀=(3-i)/2-j) :
    |j| ≤ q ∧ p+|j| ≤ 1/4+9*z/4-d/2 ∧ p+|j| ≤ 3/2-4*d/3 ∧
    3/4 ≤ s₀ ∧ s₀ ≤ 9/4 ∧ 3/4 ≤ t₀ ∧ t₀ ≤ 9/4 ∧
    11/8-9*z/8 ≤ s₀ ∧ 11/8-9*z/8 ≤ t₀ ∧ 1 ≤ 2+z-d-q := by
  have hj' : |j| ≤ q := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨hj',?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [add_comm, ← le_sub_iff_add_le,abs_le]
    constructor <;> linarith
  · rw [add_comm, ← le_sub_iff_add_le,abs_le]
    constructor <;> linarith
  all_goals linarith

#print axioms budgets
#print axioms range

end ThreeCubesResearch.IX.LossRange
