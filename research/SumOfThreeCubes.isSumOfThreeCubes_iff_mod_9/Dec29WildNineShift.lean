import Dec29WildNineFace
import Dec26WildSmall

/-! The correction to a difference of two cubic norms and the later valuation inequalities. -/
namespace ThreeCubesResearch.WildNine

variable {K : Type*} [CommRing K]

def N (r a b c : K) : K := a^3 + r*b^3 + r^2*c^3 - 3*r*a*b*c

/-- This correction is divisible by three even before specializing
the radicand. Every term has the same weighted degree. -/
theorem norm_difference (r a b c x y z : K) :
    N r a b c - N r x y z - N r (a-x) (b-y) (c-z) =
      3 * (a*x*(a-x) + r*b*y*(b-y) + r^2*c*z*(c-z) -
        r*(a*b*c - x*y*z - (a-x)*(b-y)*(c-z))) := by
  unfold N
  ring

/-- The same statement applies to opposite input signs. -/
theorem norm_sum (r a b c x y z : K) :
    N r a b c + N r x y z - N r (a+x) (b+y) (c+z) =
      3 * (-(a*x*(a+x)) - r*b*y*(b+y) - r^2*c*z*(c+z) -
        r*(a*b*c + x*y*z - (a+x)*(b+y)*(c+z))) := by
  unfold N
  ring

/-- Valuations after the projection at the next break. The discarded
terms of the total have strictly greater weight than its leading form. -/
theorem projection_gap {m u s r : ℚ} (low : -(1/2) ≤ m) (gap : m < u)
    (hu : u ≤ 0) (hr : 1/2 ≤ r) (hs : 3*s = 1+u+2*m) :
    u ≤ s ∧ s < min (m+1) (u + min 1 r) ∧
    (u = 0 → 1/3 < min (m+1) (u + min 1 r)) ∧ 0 ≤ m + min 1 r := by
  have hh : 1/2 ≤ min 1 r := le_min (by norm_num) hr
  refine ⟨by linarith, lt_min (by linarith) (by linarith), ?_, by linarith⟩
  intro h
  exact lt_min (by linarith) (by linarith)

theorem first_drop {h A : ℕ} (hh : h = 1 ∨ h = 2) (ha : 27*h < 2*A) :
    (1/2 : ℚ) ≤ (A:ℚ)/(27*h) - 1/(54*h) := by
  have hq : (27 : ℚ)*h + 1 ≤ 2*A := by exact_mod_cast Nat.succ_le_of_lt ha
  rcases hh with rfl | rfl <;> norm_num at * <;> linarith

theorem compressed_degree {R : Type*} [CommRing R] {f g : Polynomial R}
    (h : f.natDegree ≤ 71)
    (supp : ∀ i : ℕ, g.coeff i = f.coeff (3*i)) : g.natDegree ≤ 23 := by
  by_cases hg : g = 0
  · simp [hg]
  by_contra hno
  have ht := supp g.natDegree
  rw [Polynomial.coeff_natDegree, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at ht
  exact Polynomial.leadingCoeff_ne_zero.mpr hg ht

#print axioms norm_difference
#print axioms projection_gap
#print axioms first_drop
#print axioms compressed_degree

end ThreeCubesResearch.WildNine
