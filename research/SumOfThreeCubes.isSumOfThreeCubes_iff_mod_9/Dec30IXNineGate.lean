import Mathlib

/-! Weighted comparisons at a mixed quadratic and cubic change. -/
namespace ThreeCubesResearch.IX.Nine

/-- The resultant of quadratics and cubics at opposite ends
bounds a weighted sum of the two horizontal displacements. -/
theorem two_three {x y E : ℝ} (hx : x ≤ E)
    (hr : 2*x+y+min E (x+y) ≤ 3*E) : 2*x+y ≤ 2*E := by
  rcases le_total E (x+y) with h|h
  · rw [min_eq_left h] at hr
    linarith
  · linarith

theorem three_two {x y E : ℝ} (hy : y ≤ E)
    (hr : x+2*y+min E (x+y) ≤ 3*E) : x+2*y ≤ 2*E := by
  rcases le_total E (x+y) with h|h
  · rw [min_eq_left h] at hr
    linarith
  · linarith

theorem before_three {a b : ℕ} {x y E : ℝ}
    (he : 0 < E) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 2*x+y ≤ 2*E) (hb : b ≤ 4)
    (hi : 11*E ≤ 4*a*x) (ho : 13*E ≤ 4*b*y) : 5 ≤ a := by
  by_contra! h
  have ha' : (a:ℝ) ≤ 4 := by exact_mod_cast (show a ≤ 4 by omega)
  have hb' : (b:ℝ) ≤ 4 := by exact_mod_cast hb
  nlinarith

theorem eight_before_three {a b : ℕ} {x y E : ℝ}
    (he : 0 < E) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 2*x+y ≤ 2*E) (hb : b ≤ 4)
    (hi : 13*E ≤ 4*a*x) (ho : 15*E ≤ 4*b*y) : 7 ≤ a := by
  by_contra! h
  have ha' : (a:ℝ) ≤ 6 := by exact_mod_cast (show a ≤ 6 by omega)
  have hb' : (b:ℝ) ≤ 4 := by exact_mod_cast hb
  nlinarith

theorem nine_after_three {b : ℕ} {x y E : ℝ} (he : 0 < E) (hy : 0 ≤ y)
    (hr : x+2*y ≤ 2*E) (hb : b ≤ 8)
    (hi : 15*E ≤ 16*x) (ho : 17*E ≤ 4*b*y) :
    b = 8 ∧ x = 15*E/16 ∧ y = 17*E/32 := by
  have hb' : (b:ℝ) ≤ 8 := by exact_mod_cast hb
  have h1 : 17*E ≤ 32*y := by nlinarith
  have h2 : y = 17*E/32 := by linarith
  refine ⟨?_,by linarith,h2⟩
  by_contra h
  have h3 : (b:ℝ) ≤ 7 := by exact_mod_cast (show b ≤ 7 by omega)
  nlinarith

#print axioms two_three
#print axioms three_two
#print axioms before_three
#print axioms eight_before_three
#print axioms nine_after_three

end ThreeCubesResearch.IX.Nine
