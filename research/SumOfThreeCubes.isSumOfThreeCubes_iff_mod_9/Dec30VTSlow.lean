import Dec30VTInterval

/-! Elementary uniform control of both discarded endpoints and the horizon. -/
namespace ThreeCubesResearch.VT.Log

open Finset CubeDetect WT

set_option maxHeartbeats 2100000

def spare (q : ℕ) := q*size (cut q)

theorem one_size (q R : ℕ) :
    q*size R ≤ (q+1)*Nat.log 3 R + spare q := by
  rcases le_total (cut q) R with h|h
  · exact (large h).trans (Nat.le_add_right _ _)
  exact (Nat.mul_le_mul_left q (increasing h)).trans (Nat.le_add_left _ _)

theorem delay (q R : ℕ) :
    q*digits (digits R) ≤ Nat.log 3 R + spare q := by
  have e := one_size q R
  rw [size,mul_add,mul_add,show digits R=Nat.log 3 R+1 from rfl,mul_add,add_mul] at e
  rw [show digits R=Nat.log 3 R+1 from rfl]
  omega

theorem ends (k t : ℕ) :
    Nat.log 3 (2*(k+t)+4) ≤ Nat.log 3 (k+1)+Nat.log 3 (t+1)+4 := by
  have g : 2*(k+t)+4 ≤ 4*(k+1)*(t+1) := by nlinarith
  have w : 2*(k+t)+4 < 3^(Nat.log 3 (k+1)+Nat.log 3 (t+1)+4) := by
    rw [show Nat.log 3 (k+1)+Nat.log 3 (t+1)+4 =
      2+(Nat.log 3 (k+1)+1)+(Nat.log 3 (t+1)+1) by omega,pow_add,pow_add]
    refine lt_of_le_of_lt g (Nat.mul_lt_mul_of_lt_of_le' ?_ ?_ ?_)
    · exact Nat.mul_lt_mul_of_lt_of_le' (by decide) (Nat.lt_pow_succ_log_self (by decide) _).le
        (by omega)
    · exact (Nat.lt_pow_succ_log_self (by decide) _).le
    · omega
  have b := (Nat.pow_log_le_self 3 (show 2*(k+t)+4≠0 by omega)).trans_lt w
  exact le_of_lt (lt_of_not_ge fun i => b.not_ge (Nat.pow_le_pow_right (by decide) i))

theorem absorb (d t : ℕ) : d*Nat.log 3 (t+1) ≤ t+1+d^2 := by
  have h := (square (Nat.log 3 (t+1))).trans (Nat.pow_log_le_self 3 (by omega))
  nlinarith only [h,sq_nonneg ((d:ℤ)-Nat.log 3 (t+1))]

#print axioms delay
#print axioms ends
#print axioms absorb

end ThreeCubesResearch.VT.Log
