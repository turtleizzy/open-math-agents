import Mathlib

/-! Height costs at either end of an actual gap. -/
namespace ThreeCubesResearch.IX.Switch

/-- c is a raw coefficient order after forward transport, b the old
X²Y order of a cubic. The other two arguments are logarithms of
the factors Q and P of the determinant ratio. -/
theorem cubic_side {b c u v : ℕ} (h : c ≤ b + u+v) :
    2*u ≤ min (b+u) (2*u) ∨ 2*v ≤ min (2*(u+v)-c+v) (2*v) := by
  omega

/-- Taking integer parts of the height comparisons. All constants
and terms small compared with the gap can be absorbed by w/4. -/
theorem forward_height {d k h : ℕ} {w : ℝ} (hw : 0 < w)
    (bound : (k : ℝ)*w ≤ (d+1/2-2*(h : ℝ))*w + w/4) :
    k+2*h ≤ d := by
  by_contra! hn
  have hx : (d : ℝ)+1 ≤ k+2*(h : ℝ) := by exact_mod_cast (show d+1 ≤ k+2*h by omega)
  nlinarith [mul_le_mul_of_nonneg_right hx hw.le]

theorem backward_height {d k h : ℕ} {w : ℝ} (hw : 0 < w)
    (bound : (k : ℝ)*w ≤ (d-1/2-2*(h : ℝ))*w + w/4) :
    k+2*h+1 ≤ d := by
  by_contra! hn
  have hx : (d : ℝ) ≤ k+2*(h : ℝ) := by exact_mod_cast (show d ≤ k+2*h by omega)
  nlinarith [mul_le_mul_of_nonneg_right hx hw.le]

/-- If the actual change has a double height cost at one end of the
gap and the degrees do not exceed seven, its multiplicity is ≤ 3. -/
theorem cubic_small {d s k h b : ℕ} (hd : d ≤ 7) (hs : s ≤ 7)
    (hcost : 2*k+2*h ≤ d ∨ 2*k+2*b+1 ≤ s) : k ≤ 3 := by omega

#print axioms cubic_side
#print axioms forward_height
#print axioms backward_height
#print axioms cubic_small

end ThreeCubesResearch.IX.Switch
