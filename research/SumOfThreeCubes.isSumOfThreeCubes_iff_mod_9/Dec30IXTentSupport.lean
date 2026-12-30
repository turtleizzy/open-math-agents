import Mathlib

/-! A coefficient in the projected outer denominator. -/
namespace ThreeCubesResearch.IX.Tent

open Polynomial

/-- A missing middle coefficient of a product forces support in
the other factor. This is applied to a binomial of degree m+n and
a factor f of degree n. -/
theorem small_index {K : Type*} [Field K] {f G : K[X]} {n : ℕ}
    (hn : f.coeff n ≠ 0) (hc : G.coeff 0 ≠ 0)
    (h : (G*f).coeff n = 0) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ G.coeff i ≠ 0 := by
  by_contra! h0
  apply mul_ne_zero hc hn
  rw [coeff_mul] at h
  rw [Finset.sum_eq_single (0,n)] at h
  · exact h
  · intro ij hij h'ij
    rcases ij with ⟨i,j⟩
    have heq : i+j=n := by simpa using hij
    simp only [ne_eq, Prod.mk.injEq] at h'ij
    exact mul_eq_zero_of_left (h0 i (by omega) (by omega)) _
  · simp

/-- In the case c=0 the outer factor has the shape C a + X*D.
The prior result forces a coefficient of D of index below n. -/
theorem right_drop {K : Type*} [Field K] {f D : K[X]} {a : K} {n : ℕ}
    (hn : f.coeff n ≠ 0) (ha : a ≠ 0)
    (h : ((C a+X*D)*f).coeff n = 0) :
    ∃ i : ℕ, i < n ∧ D.coeff i ≠ 0 := by
  obtain ⟨i,hi,hij,hc⟩ := small_index hn (by simpa using ha) h
  cases i with
  | zero => omega
  | succ i =>
    refine ⟨i,by omega,?_⟩
    simpa [coeff_X_mul] using hc

#print axioms small_index
#print axioms right_drop

end ThreeCubesResearch.IX.Tent
