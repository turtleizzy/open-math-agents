import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Arithmetic of the additional ties in degrees up to 89. -/
namespace ThreeCubesResearch.QC

namespace Jet

theorem classify_tie (A h j k : ℕ) (ha : A % 9 = 5) (hh : h=1 ∨ h=2)
    (hj : j+9*h ≤ 29) (hk : 0 < k) (ht : 2*k < j) (hr : (A*j)%9 = k%9) :
    (j = 2*k + 9 ∧ k ≤ 5) ∨ (j=20 ∧ k=1 ∧ h=1) := by
  have hl : j%9 = (2*k)%9 := by
    calc
      j%9 = ((2*A)%9*j)%9 := by rw [show 2*A%9=1 by omega,one_mul]
      _ = (2*(A*j))%9 := by rw [Nat.mod_mul_mod,mul_assoc]
      _ = (2*k)%9 := by rw [← Nat.mul_mod_mod,hr,Nat.mul_mod_mod]
  omega

theorem residual_tie (j k v : ℕ)
    (hs : (j = 2*k + 9 ∧ k ≤ 5) ∨ (j=20 ∧ k=1)) (hk : 0 < k)
    (hv : v<k) (hr : j%3 = (2*k+v)%3) :
    ¬9 ∣ j ∧ (v=0 ∨ ((j=17 ∨ j=19) ∧ v=3)) := by
  omega

theorem lowest_tie (j i : ℕ) (hj : j=17 ∨ j=19)
    (hi : i ≤ 28) (hd : j ∣ i+6) : ¬ 3 ∣ i+18 := by
  rcases hj with rfl | rfl <;> omega

theorem exponent_81 (A i : ℕ) (ha : A%3=2) (hi : i≤2)
    (hp : (A*i)%27 = 4) : A%27 = 2 ∧ i=2 := by
  have h : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h with rfl | rfl | rfl <;> omega

theorem q_only (i j : ℕ) (hi : i ≤ 29) (hj : 5 ≤ j ∧ j ≤ 17)
    (hr : (2*i)%27 = j+9) : i<27 := by
  by_contra h
  have hx : i=27 ∨ i=28 ∨ i=29 := by omega
  rcases hx with rfl | rfl | rfl <;> omega

theorem m_only (i j : ℕ) (hi : i ≤ 2) (hj : 13 ≤ j ∧ j ≤ 26)
    (hr : (2*i)%27 = j) : False := by
  rw [Nat.mod_eq_of_lt (show 2*i < 27 by omega)] at hr
  omega

theorem simple_boundary (l : ℤ) (hl : 0 ≤ l ∧ l < 2)
    (hs : 3 ∣ 1-4-l) : l=0 := by omega

#print axioms classify_tie
#print axioms residual_tie
#print axioms lowest_tie
#print axioms exponent_81
#print axioms q_only
#print axioms m_only
#print axioms simple_boundary

end Jet

end ThreeCubesResearch.QC
