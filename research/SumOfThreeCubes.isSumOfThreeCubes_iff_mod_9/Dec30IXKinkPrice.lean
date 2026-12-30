import Mathlib

/-! The two interior comparisons and the meeting of two quadratic factors. -/
namespace ThreeCubesResearch.IX.Kink

/-- A minimum of lines through or above the endpoints. If its two
active endpoint slopes are adjacent in the slope list, the full
envelope is the minimum of those two lines. -/
theorem two_slopes {e t p q g : ℝ} (ht : 0 ≤ t) (he : t ≤ e)
    (hl : g ≤ p*t) (hr : g ≤ q*(e-t))
    (active : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ a+b*e ∧ g = a+b*t ∧ (p ≤ b ∨ b ≤ -q)) :
    g = min (p*t) (q*(e-t)) := by
  apply le_antisymm (le_min hl hr)
  obtain ⟨a,b,ha,hb,hg,h|h⟩ := active
  · exact (min_le_left _ _).trans (by nlinarith)
  · have h1 := mul_nonpos_of_nonpos_of_nonneg (show b + q ≤ 0 by linarith) (sub_nonneg.mpr he)
    exact (min_le_right _ _).trans (by nlinarith)

theorem reverse_flat {e L k y : ℝ} {g : ℝ → ℝ}
    (he : 0 < e) (hk : L < k) (hy : y ≤ e) (h0 : g 0 = 0)
    (h : ∀ t, 0 ≤ t → t ≤ e → k*min (e-t) y = L*(e-t)+g t) :
    k*y = L*e ∧ y < e ∧ ∀ t, 0 ≤ t → t ≤ e → t ≤ e-y → g t = L*t := by
  have h1 := h 0 le_rfl he.le
  rw [sub_zero,h0,add_zero,min_eq_right hy] at h1
  refine ⟨h1,?_,?_⟩
  · exact hy.lt_of_ne (fun hy' => by rw [hy'] at h1; nlinarith)
  · intro t h₀ h₁ h₂
    have h3 := h t h₀ h₁
    rw [min_eq_right (show y ≤ e-t by linarith),h1] at h3
    linarith

/-- The cubic has incoming slope 1/4, outgoing slope -3/4.
At t=7e/10 the order of the following denominator is too small. -/
theorem cubic {e y g z u : ℝ} (he : 0 < e) (hy : 5*e/4 ≤ 3*y)
    (hg : g = min ((1/4)*(7*e/10)) ((3/4)*(e-7*e/10)))
    (hz : 2*g ≤ z) (hu : u ≤ 3*e/10)
    (compare : u < z → 3*min (3*e/10) y = 5/4*(3*e/10)+g+u) : False := by
  rw [min_eq_left (by linarith : (1/4)*(7*e/10) ≤ (3/4)*(e-7*e/10))] at hg
  have h := compare (by linarith)
  rw [min_eq_left (by linarith : 3*e/10 ≤ y)] at h
  linarith

theorem quartic_start {t g z : ℝ} (ht : 0 < t) (hg : 3*t/4 ≤ g)
    (hz : 2*g ≤ z) (hden : g+z ≤ 7*t/4) : False := by
  linarith

/-- The quartic has the opposite slopes 3/4 and -1/4. At t=3e/10
the denominator is too divisible for the first cross. -/
theorem quartic {e x g z : ℝ} (he : 0 < e) (hx : 5*e/4 ≤ 3*x)
    (hg : g = min ((3/4)*(3*e/10)) ((1/4)*(e-3*e/10)))
    (hz : 2*g ≤ z)
    (compare : 3*e/10 < z → 3*min (3*e/10) x = 9/4*(3*e/10)+g) : False := by
  rw [min_eq_right (by linarith : (1/4)*(e-3*e/10) ≤ (3/4)*(3*e/10))] at hg
  have h := compare (by linarith)
  rw [min_eq_left (by linarith : 3*e/10 ≤ x)] at h
  linarith

theorem meeting {e x y g z : ℝ} (he : 0 < e)
    (hy : 2*y = 3/4*e) (hg : g = 3/4*(e-y)) (hz : 2*g ≤ z)
    (compare : e-y < z → 2*min (e-y) x = 5/4*(e-y)+g) :
    e-y = 5*e/8 ∧ e-y ≤ x ∧ y < e := by
  have h := compare (by linarith)
  exact ⟨by linarith,by linarith [min_le_right (e-y) x],by linarith⟩

#print axioms two_slopes
#print axioms reverse_flat
#print axioms cubic
#print axioms quartic_start
#print axioms quartic
#print axioms meeting

end ThreeCubesResearch.IX.Kink
