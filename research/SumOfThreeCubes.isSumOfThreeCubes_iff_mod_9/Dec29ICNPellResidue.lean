import Dec29ICNPell
import Mathlib.Data.ZMod.Basic

/-! At three and seven the admissible levels give the initial point classes.
The second and third tests describe the exceptional parity configurations. -/

namespace ThreeCubesResearch.ICN.Pell

def pair {k : ℕ} (m : ZMod k) := m=0 ∨ m=1 ∨ m= -1 ∨ m=2 ∨ m= -2

instance {k : ℕ} (m : ZMod k) : Decidable (pair m) := by
  unfold pair
  infer_instance

def deltaUnit (m : ZMod 9) := m=1 ∨ m= -1

instance (m : ZMod 9) : Decidable (deltaUnit m) := by
  unfold deltaUnit
  infer_instance

theorem three :
    ∀ n : ZMod 9, n≠4 → n≠5 → ∃ c : ZMod 9, pair (n-c^3) := by
  decide

theorem seven :
    ∀ n : ZMod 7, ∃ c : ZMod 7, pair (n-c^3) := by
  decide

theorem val_one :
    ∀ n c : ZMod 9, (n=3 ∨ n= -3) → pair (n-c^3) →
      (n-c^3=2 ∨ n-c^3= -2) := by
  decide

theorem val_two :
    ∀ c : ZMod 9, c^3 ≠ 0 → deltaUnit (0-c^3) := by
  decide

theorem val_zero :
    ∀ n : ZMod 9, (n≠0 ∧ n≠3 ∧ n≠ -3) →
      (deltaUnit n ↔ deltaUnit (n*n)) := by
  decide

#print axioms three
#print axioms seven
#print axioms val_one
#print axioms val_two
#print axioms val_zero
end ThreeCubesResearch.ICN.Pell
