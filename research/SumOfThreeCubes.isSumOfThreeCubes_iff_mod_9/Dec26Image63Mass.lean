import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A first-moment bound for the simultaneous nonvanishing of two local
images in an odd-dimensional 2-Selmer group of dimension one.
Use the sizes of the full space, each kernel, and the common kernel. -/
namespace ThreeCubesResearch.LocalHalf
open Finset

def Good (m a b : ℤ) : ℤ := if m=2 ∧ a=1 ∧ b=1 then 1 else 0

theorem mass {m a b c : ℤ} (odd : m=2 ∨ 8≤m) (pos : 1≤c)
    (left : c≤a) (right : c≤b) (index : m≤2*b) :
    3*(m-a-b+c) ≤ 3*Good m a b + 2*(m-2) := by
  unfold Good
  split <;> omega

theorem mass_four {m a b c : ℤ} (odd : m=2 ∨ 8≤m) (pos : 1≤c)
    (left : c≤a) (right : c≤b) (index : m≤4*b) :
    m-a-b+c ≤ Good m a b + (m-2) := by
  unfold Good
  split <;> omega

theorem aggregate {ι : Type*} (s : Finset ι) (m a b c : ι → ℤ)
    (hyp : ∀ i∈s, (m i=2 ∨ 8≤m i) ∧ 1≤c i ∧ c i≤a i ∧ c i≤b i ∧ m i≤2*b i) :
    (∑ i ∈ s, m i) - 3*(∑ i ∈ s, a i) - 3*(∑ i ∈ s, b i) + 3*(∑ i ∈ s, c i) +
      4*s.card ≤ 3*∑ i ∈ s, Good (m i) (a i) (b i) := by
  have h := sum_le_sum (s:=s) (fun i hi => mass (hyp i hi).1 (hyp i hi).2.1
    (hyp i hi).2.2.1 (hyp i hi).2.2.2.1 (hyp i hi).2.2.2.2)
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at h
  linarith

end ThreeCubesResearch.LocalHalf
