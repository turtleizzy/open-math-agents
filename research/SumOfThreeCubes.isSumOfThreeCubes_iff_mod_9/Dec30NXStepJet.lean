import Dec30NXStepIndependent

/-! An elementary derivative recurrence for the auxiliary polynomial. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {F : Type*} [Field F]

noncomputable def jet (f : F[X]) (k i : ℕ) : ℕ → F[X]
  | 0 => X^i
  | l+1 => f * derivative (jet f k i l) + C ((k:F)-l)*derivative f*jet f k i l

theorem shift (f x : F[X]) (k : ℕ) :
    f*derivative (f^k*x)=f^k*(C (k:F)*derivative f*x+f*derivative x) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_mul,derivative_pow,Nat.succ_sub_one,pow_succ]
    push_cast
    ring

theorem weighted (f x : F[X]) (k : ℕ) :
    f^(k+1)*derivative x=f*derivative (f^k*x)-C (k:F)*derivative f*(f^k*x) := by
  rw [shift,pow_succ]
  ring

theorem jet_id (f P : F[X]) (d : derivative P=0) (k i l : ℕ) :
    f^l*derivative^[l] (P*X^i*f^k)=f^k*(P*jet f k i l) := by
  induction l with
  | zero => simp [jet,mul_comm]
  | succ l ih =>
    rw [iterate_succ_apply',weighted,ih,shift,derivative_mul,d,jet,map_sub]
    ring

theorem jet_degree (f : F[X]) (k i l : ℕ) :
    (jet f k i l).natDegree ≤ i+l*f.natDegree := by
  induction l with
  | zero => simp [jet]
  | succ l ih =>
    rw [jet,Nat.succ_mul]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      have := natDegree_derivative_le (jet f k i l)
      omega
    apply natDegree_mul_le.trans
    have := (natDegree_C_mul_le ((k:F)-l) (derivative f)).trans (natDegree_derivative_le f)
    omega

#print axioms jet_id
#print axioms jet_degree

end Step

end ThreeCubesResearch.NX
