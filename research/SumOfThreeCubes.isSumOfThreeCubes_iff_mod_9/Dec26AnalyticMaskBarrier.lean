import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

/-! A finite lower bound on the mean of a nonnegative square-test mask
from the number of subsets in the support of its Walsh expansion. A
point of the cube is the subset of local tests giving the negative sign. -/
namespace ThreeCubesResearch.Dec26AnalyticMaskBarrier

variable {ι : Type*} [DecidableEq ι]

def bit (x : Finset ι) (i : ι) : ℚ := if i ∈ x then -1 else 1

def walsh (s x : Finset ι) : ℚ := ∏ i ∈ s, bit x i

def coefficient (u : Finset ι) (f : Finset ι → ℚ) (s : Finset ι) : ℚ :=
  ∑ x ∈ u.powerset, f x * walsh s x

private theorem sign_values (s x : Finset ι) : walsh s x = 1 ∨ walsh s x = -1 := by
  induction s using Finset.induction_on with
  | empty => simp [walsh]
  | @insert i s hi ih =>
    simp only [walsh, Finset.prod_insert hi] at *
    by_cases hx : i ∈ x <;> rcases ih with h | h <;> rw [h] <;> simp [bit, hx]

theorem kernel_at_origin (u x : Finset ι) (hx : x ⊆ u) :
    ∑ s ∈ u.powerset, walsh s x = if x = ∅ then (2:ℚ)^u.card else 0 := by
  unfold walsh
  rw [← Finset.prod_one_add]
  by_cases he : x = ∅
  · simp [he, bit, one_add_one_eq_two]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    rw [if_neg he]
    exact Finset.prod_eq_zero (hx hi) (by simp [bit, hi])

theorem inversion_at_origin (u : Finset ι) (f : Finset ι → ℚ) :
    ∑ s ∈ u.powerset, coefficient u f s = f ∅ * (2:ℚ)^u.card := by
  unfold coefficient
  rw [Finset.sum_comm]
  calc
    _ = ∑ x ∈ u.powerset, f x * (if x = ∅ then (2:ℚ)^u.card else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.mul_sum, kernel_at_origin u x (Finset.mem_powerset.mp hx)]
    _ = _ := by simp [mul_ite]

/-- If all the nonzero Fourier coefficients of a nonnegative weight occur
in a set of k subsets, its value at all-positive tests is at most k times
its uniform mean. The unnormalized statement avoids division at k=0. -/
theorem nonnegative_mask_bound (u : Finset ι) (f : Finset ι → ℚ)
    (spectrum : Finset (Finset ι)) (hs : spectrum ⊆ u.powerset)
    (hpos : ∀ x ∈ u.powerset, 0 ≤ f x)
    (hsupp : ∀ s ∈ u.powerset, s ∉ spectrum → coefficient u f s = 0) :
    f ∅ * (2:ℚ)^u.card ≤ (spectrum.card:ℚ) * ∑ x ∈ u.powerset, f x := by
  rw [← inversion_at_origin u f, ← Finset.sum_subset hs hsupp]
  calc
    _ ≤ ∑ _s ∈ spectrum, ∑ x ∈ u.powerset, f x := by
      apply Finset.sum_le_sum
      intro s _
      apply Finset.sum_le_sum
      intro x hx
      rcases sign_values s x with h | h
      · simp [h]
      · simpa [h] using neg_le_self (hpos x hx)
    _ = _ := by simp

end ThreeCubesResearch.Dec26AnalyticMaskBarrier
#print axioms ThreeCubesResearch.Dec26AnalyticMaskBarrier.kernel_at_origin
#print axioms ThreeCubesResearch.Dec26AnalyticMaskBarrier.inversion_at_origin
#print axioms ThreeCubesResearch.Dec26AnalyticMaskBarrier.nonnegative_mask_bound
