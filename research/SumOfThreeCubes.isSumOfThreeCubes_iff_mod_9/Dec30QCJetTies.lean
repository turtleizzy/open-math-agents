import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The first-tie arithmetic through degree eighty-three. -/
namespace ThreeCubesResearch.QC

namespace Jet

theorem tie_list (A h j k : ℕ) (ha : A % 9 = 5) (hh : h=1 ∨ h=2)
    (hj : j+9*h ≤ 27) (hk : 0 < k) (ht : 2*k ≤ j) (hr : (A*j)%9 = k%9) :
    2*k=j ∨ (h=1 ∧ ((j=11 ∧ k=1) ∨ (j=13 ∧ k=2) ∨
      (j=15 ∧ k=3) ∨ (j=17 ∧ k=4))) := by
  have hl : j%9 = (2*k)%9 := by
    calc
      j%9 = ((2*A)%9*j)%9 := by rw [show 2*A%9=1 by omega,one_mul]
      _ = (2*(A*j))%9 := by rw [Nat.mod_mul_mod,mul_assoc]
      _ = (2*k)%9 := by rw [← Nat.mul_mod_mod,hr,Nat.mul_mod_mod]
  clear hr ha A
  have hd : 2*k=j ∨ j=2*k+9 := by omega
  rcases hd with hd|hd
  · exact Or.inl hd
  right
  have hs : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases hs with rfl|rfl|rfl|rfl <;> simp [hd] <;> omega

theorem tie_unit (h v : ℕ) (hh : h=1 ∨ h=2) (hv : v<h) (hr : 3 ∣ v) : v=0 := by
  omega

theorem strict_tie (j k v : ℕ)
    (hj : (j=11 ∧ k=1) ∨ (j=13 ∧ k=2) ∨ (j=15 ∧ k=3) ∨ (j=17 ∧ k=4))
    (hv : v<k) (hr : j%3=(2*k+v)%3) :
    ¬ 9 ∣ j ∧ (v=0 ∨ (j=17 ∧ k=4 ∧ v=3)) := by
  rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem only_eleven (e : ℕ) (he : e ≤ 27) (hr : 17 ∣ e+2*3) : e=11 := by omega

theorem multiplicities (h : ℕ) (hh : h=1 ∨ h=2) :
    ¬3 ∣ 11*h ∧ ¬3 ∣ 2*h := by omega

#print axioms tie_list
#print axioms tie_unit
#print axioms strict_tie
#print axioms only_eleven
#print axioms multiplicities

end Jet

end ThreeCubesResearch.QC
