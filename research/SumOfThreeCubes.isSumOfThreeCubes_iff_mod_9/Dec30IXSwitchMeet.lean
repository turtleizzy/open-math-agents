import Mathlib

/-! Coverage by the two quadratic contacts at a switch. -/
namespace ThreeCubesResearch.IX.Switch

/-- The incoming exponent at a switch must be m. The outgoing one
is either m or m+1. -/
theorem at_switch {m a b : ℕ} {E x y : ℝ}
    (hm : 1 ≤ m) (ha : a ≤ m) (hb : b ≤ m+1)
    (he : 0 < E) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (disjoint : x+y ≤ E)
    (left : (2*(m:ℝ)-1)*E ≤ 4*a*x)
    (right : (2*(m:ℝ)+1)*E ≤ 4*b*y) :
    a = m ∧ m ≤ b := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hb' : (b:ℝ) ≤ m+1 := by exact_mod_cast hb
  have h : a = m := by
    by_contra! hne
    have h1 : (a:ℝ)+1 ≤ m := by exact_mod_cast (show a+1 ≤ m by omega)
    have h2 : (2*(m:ℝ)-1)*E ≤ 4*(m-1:ℝ)*x := by nlinarith
    have h3 : (2*(m:ℝ)+1)*E ≤ 4*(m+1:ℝ)*y := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (m:ℝ)+1 by linarith)
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (m:ℝ)-1 by linarith)
    have h6 := mul_le_mul_of_nonneg_left disjoint (show 0 ≤ (m:ℝ)^2-1 by nlinarith)
    linarith only [he,h4,h5,h6]
  subst a
  refine ⟨rfl,?_⟩
  have hp : 0 < y := by
    by_contra! h0
    have hy0 : y = 0 := by linarith
    rw [hy0] at right
    nlinarith
  by_contra! hne
  have h1 : (b:ℝ) < m := by exact_mod_cast hne
  nlinarith [mul_le_mul_of_nonneg_left disjoint (show (0:ℝ) ≤ m by positivity)]

theorem saturated {m : ℕ} {E x y : ℝ} (hm : 1 ≤ m)
    (disjoint : x+y ≤ E) (left : (2*(m:ℝ)-1)*E ≤ 4*m*x)
    (right : (2*(m:ℝ)+1)*E ≤ 4*m*y) :
    x+y = E ∧ (2*(m:ℝ)-1)*E = 4*m*x ∧ (2*(m:ℝ)+1)*E = 4*m*y := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h := mul_le_mul_of_nonneg_left disjoint hm'.le
  have h1 : (m:ℝ)*(x+y) = m*E := by linarith
  exact ⟨mul_left_cancel₀ hm'.ne' h1,by linarith,by linarith⟩

theorem earlier {u v e L y E r : ℝ}
    (he : L*E+r ≤ e*y) (hp : v*y ≤ r) (hx : e = u+v) :
    L*E ≤ u*y := by
  subst e
  linarith

#print axioms at_switch
#print axioms saturated
#print axioms earlier

end ThreeCubesResearch.IX.Switch
