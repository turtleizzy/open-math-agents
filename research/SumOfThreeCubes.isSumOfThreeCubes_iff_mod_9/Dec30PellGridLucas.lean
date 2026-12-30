import Dec30SieveSequence
import Dec30PellGridColors

/-! An elementary recurrence detects return times of the split Pell unit. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

def lucas (U : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | i+2 => 2*U*lucas U (i+1) - lucas U i

theorem lucas_growth {U : ℤ} (h : U≠0) (i : ℕ) :
    (lucas U i).natAbs < (lucas U (i+1)).natAbs ∧
    (lucas U (i+1)).natAbs ≤ (2*U.natAbs+1)^i := by
  induction i with
  | zero => simp [lucas]
  | succ i ih =>
    have a : 1≤ U.natAbs := Int.natAbs_pos.mpr h
    have e := Int.natAbs_add_le (lucas U (i+2)) (lucas U i)
    have t : lucas U (i+2)+lucas U i = 2*U*lucas U (i+1) := by
      rw [lucas,sub_add_cancel]
    rw [t,Int.natAbs_mul,Int.natAbs_mul,show (2:ℤ).natAbs=2 by rfl] at e
    constructor
    · nlinarith only [a,ih.1,e, Nat.mul_le_mul_right (lucas U (i+1)).natAbs a]
    rw [lucas]
    apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,show (2:ℤ).natAbs=2 by rfl,pow_succ]
    nlinarith only [ih.1,ih.2,Nat.mul_le_mul_left U.natAbs ih.2]

theorem lucas_size {U : ℤ} (h : U≠0) (i : ℕ) (u : 0< i) :
    0<(lucas U i).natAbs ∧ (lucas U i).natAbs ≤ (2*U.natAbs+1)^i := by
  cases i with
  | zero => omega
  | succ i =>
    have e := lucas_growth h i
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) e.1,
      e.2.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))⟩

theorem lucas_id {F : Type*} [Field F] {x y : F} {U : ℤ}
    (a : x+y=2*(U:F)) (b : x*y=1) (j : ℕ) :
    x^j-y^j=(x-y)*(lucas U j:F) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [lucas]
  | one => simp [lucas]
  | more j i h =>
    rw [lucas]
    push_cast
    rw [← a,mul_sub,mul_left_comm (x-y),←h,←i]
    rw [pow_succ x (j+1),pow_succ y (j+1),pow_succ x j,pow_succ y j]
    linear_combination (y^j-x^j)*b

#print axioms lucas_size
#print axioms lucas_id

end ThreeCubesResearch.PellGrid
