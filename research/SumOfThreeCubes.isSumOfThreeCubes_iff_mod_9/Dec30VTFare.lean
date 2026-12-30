import Dec30VTSlow

/-! A single sequence of primes controls every interval with an exponent approaching 2/3. -/
namespace ThreeCubesResearch.VT.Log

open Finset CubeDetect WT Monitor
open scoped Classical

set_option maxHeartbeats 2300000

variable {f : ℕ → ℕ} {m : ℤ} {k t : ℕ}

def expense (q : ℕ) :=
  2*loss q + 15*spare q + 48*(q+1) + 1 + (12*(q+1))^2

theorem adjusted (r : Track f) (z : Noncube m) (h : Quiet f m k t) (q : ℕ) :
    3*q*t ≤ t + (2*q+5)*Nat.log 3 (volume m) +
      12*(q+1)*Nat.log 3 (k+1) + expense q := by
  have a := Nat.mul_le_mul_left q (interval r z h)
  have b := budget (S:=WT.support m) (H:=volume m) q le_rfl
    (fun _ i => (Nat.prime_of_mem_primeFactors (mem_filter.mp i).1).pos)
  have c := delay q (volume m)
  have d := one_size q (2*(k+t)+4)
  have e := Nat.mul_le_mul_left (q+1) (ends k t)
  have g := absorb (12*(q+1)) t
  unfold expense
  nlinarith only [a,b,c,d,e,g]

def overhead (u : ℕ) := expense (7*u+1)

def price (u k R : ℕ) :=
  (2*u+1)*Nat.log 3 R + (12*u+4)*Nat.log 3 (k+1) + overhead u

theorem pay (r : Track f) (z : Noncube m) (h : Quiet f m k t) (u : ℕ) :
    3*u*t ≤ price u k (volume m) := by
  have a := adjusted r z h (7*u+1)
  unfold price overhead
  nlinarith only [a,Nat.zero_le t,Nat.zero_le (Nat.log 3 (k+1)),Nat.zero_le (expense (7*u+1))]

theorem bound (r : Track f) (z : Noncube m) (h : Quiet f m k t) (u : ℕ) :
    (3^t)^(3*u) ≤ 3^(overhead u)*(k+1)^(12*u+4)*(volume m)^(2*u+1) := by
  calc
    _ = 3^(3*u*t) := by rw [←pow_mul,mul_comm t]
    _ ≤ 3^price u k (volume m) := Nat.pow_le_pow_right (by decide) (pay r z h u)
    _ = 3^(overhead u)*(3^Nat.log 3 (k+1))^(12*u+4)*(3^Nat.log 3 (volume m))^(2*u+1) := by
      rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
      unfold price
      congr 1
      ring
    _ ≤ _ := by
      gcongr
      · exact Nat.pow_log_le_self _ (by omega)
      · exact Nat.pow_log_le_self _ (volume_pos _).ne'

#print axioms adjusted
#print axioms pay
#print axioms bound

end ThreeCubesResearch.VT.Log
