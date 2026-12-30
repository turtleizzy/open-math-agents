import Mathlib

/-! Propagation of the top term through the preceding change. -/
namespace ThreeCubesResearch.IX.Relay

open Polynomial

variable {K : Type*} [Field K] {R S U V : K[X]}

/-- If one factor has positive degree and the two products differ by
a constant, both products have the same degree. -/
theorem match_top (hR : R ≠ 0) (hS : S ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (h : (R * V - S * U).natDegree = 0) (hdeg : 0 < U.natDegree) :
    R.natDegree + V.natDegree = S.natDegree + U.natDegree := by
  rw [← natDegree_mul hR hV, ← natDegree_mul hS hU]
  have hpos : 0 < (S * U).natDegree := by
    rw [natDegree_mul hS hU]
    omega
  rcases lt_trichotomy (R * V).natDegree (S * U).natDegree with hlt | heq | hgt
  · rw [natDegree_sub_eq_right_of_natDegree_lt hlt] at h
    omega
  · exact heq
  · rw [natDegree_sub_eq_left_of_natDegree_lt hgt] at h
    omega

/-- Use the top Y-indices twice, with the second denominator degree
weakly decreasing on the smaller scale. -/
theorem two_tops {l i h : ℕ}
    {K' : Type*} [Field K'] {R' S' U' V' : K'[X]}
    (hR : R ≠ 0) (hS : S ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hR' : R' ≠ 0) (hS' : S' ≠ 0) (hU' : U' ≠ 0) (hV' : V' ≠ 0)
    (h₀ : (R * V - S * U).natDegree = 0)
    (h₁ : (R' * V' - S' * U').natDegree = 0)
    (hdeg : V.natDegree + i + 1 ≤ U.natDegree)
    (hi : 0 < i) (hu : U'.natDegree = i) (hv : V'.natDegree + 1 = l)
    (hs : S'.natDegree ≤ S.natDegree) (hr : R.natDegree ≤ h) :
    l ≤ h := by
  have h₂ := match_top hR hS hU hV h₀ (by omega)
  have h₃ := match_top hR' hS' hU' hV' h₁ (by omega)
  omega

#print axioms match_top
#print axioms two_tops

end ThreeCubesResearch.IX.Relay
