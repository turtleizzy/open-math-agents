import Dec30IXConeSparse

/-! The high coefficients at a boundary cubic change. -/
namespace ThreeCubesResearch.IX.Extreme

open Polynomial

/-- Two high coefficients occur in any nonzero polynomial with a
nonzero root of multiplicity b, for b positive. -/
theorem two_high {K : Type*} [Field K] [CharZero K]
    {P : K[X]} {a : K} {b : ℕ} (ha : a ≠ 0) (hp : P ≠ 0)
    (hb : 0 < b) (h : (X-C a)^b ∣ P) :
    ∃ i j : ℕ, b ≤ i+1 ∧ i < j ∧ P.coeff i ≠ 0 ∧ P.coeff j ≠ 0 := by
  have hcard := Cone.root_lt_terms ha hp h
  have htop := natDegree_mem_support_of_nonzero hp
  have hnt : ∃ i ∈ P.support.erase P.natDegree, b ≤ i+1 := by
    by_contra! hall
    have hs : P.support.erase P.natDegree ⊆ Finset.range (b-1) := by
      intro i hi
      exact Finset.mem_range.mpr (by have := hall i hi; omega)
    have hle := Finset.card_le_card hs
    rw [Finset.card_erase_of_mem htop, Finset.card_range] at hle
    omega
  obtain ⟨i,hi,hb'⟩ := hnt
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
  exact ⟨i,P.natDegree,hb',
    lt_of_le_of_ne (le_natDegree_of_ne_zero (mem_support_iff.mp hmem)) hne,
    mem_support_iff.mp hmem,mem_support_iff.mp htop⟩

/-- The two high terms cannot both be matched by the only possible
index of the other product at the given weight. -/
theorem content {K : Type*} [Field K] [CharZero K]
    {P : K[X]} {a : K} {b n : ℕ} {v ξ J M : ℝ}
    (ha : a ≠ 0) (hp : P ≠ 0) (hb : 0 < b) (h : (X-C a)^b ∣ P)
    (hv : 0 < v) (hj : ξ ≤ J)
    (hcancel : ∀ i : ℕ, P.coeff i ≠ 0 → ξ+b*v-i*v < M → i=n) :
    M ≤ J+v := by
  by_contra! hlt
  obtain ⟨i,j,hi,hij,h₁,h₂⟩ := two_high ha hp hb h
  have hri : (b : ℝ) ≤ i+1 := by exact_mod_cast hi
  have hrj : (i : ℝ) < j := by exact_mod_cast hij
  have hi' := hcancel i h₁ (by
    linarith [mul_le_mul_of_nonneg_right hri hv.le])
  have hj' := hcancel j h₂ (by
    linarith [mul_le_mul_of_nonneg_right hri hv.le, mul_lt_mul_of_pos_right hrj hv])
  omega

/-- The capped height test on the first gap locates the middle
terms of the cubic and forces a double height. -/
theorem double {w e y H c : ℝ} (he : 1 ≤ e) (hw : 0 < w)
    (hc : e * max 0 (2*w-y) ≤ c)
    (hh : min (w+y) (2*w) ≤ H)
    (ha : c + e*H < (2*e+1/2)*w) :
    w < y ∧ 2*w ≤ H := by
  have hy : w < y := by
    by_contra! h
    rw [max_eq_right (by linarith : 0 ≤ 2*w-y)] at hc
    rw [min_eq_left (by linarith : w+y ≤ 2*w)] at hh
    nlinarith [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ e)]
  rw [min_eq_right (by linarith : 2*w ≤ w+y)] at hh
  exact ⟨hy,hh⟩

#print axioms two_high
#print axioms content
#print axioms double

end ThreeCubesResearch.IX.Extreme
