import FiniteProgression
import PackedHistogram

/-! Pack the integer logarithm tags of consecutive primes into fixed-width digits.
A certificate may assemble adjacent blocks by shifts, then read every residue
class at a smaller endpoint from that same packed value. -/
namespace GoldbachFinite
open Finset

def radix : ℕ := 2^52

def primeDigit (bits p : ℕ) : ℕ :=
  if primeTest bits p then logIndex p*packBase+1 else 0

def packRun (bits lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => primeDigit bits lo + radix * packRun bits (lo+1) j

/-- Evaluate a block using only its local composite bits. -/
def packLocal (mask p j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    (if decide (2 ≤ p) && !(mask.testBit j) then logIndex p*packBase+1 else 0) +
      radix * packLocal mask (p+1) (j+1) k

lemma pack_local_eq (bits lo len : ℕ) :
    packRun bits lo len = packLocal ((bits >>> lo) % 2^len) lo 0 len := by
  let m := (bits >>> lo) % 2^len
  suffices hh : ∀ j k : ℕ, j+k≤len →
      packRun bits (lo+j) k = packLocal m (lo+j) j k by simpa using hh 0 len (by omega)
  intro j k
  induction k generalizing j with
  | zero => simp [packRun,packLocal]
  | succ k ih =>
    intro h
    have hbit : m.testBit j = bits.testBit (lo+j) := by
      simp [m,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,show j<len by omega]
    rw [packRun,packLocal,show lo+j+1=lo+(j+1) by omega,ih (j+1) (by omega)]
    simp [primeDigit,primeTest,hbit]

theorem pack_run_sum (bits lo l : ℕ) :
    packRun bits lo l = ∑ i ∈ range l, primeDigit bits (lo+i)*radix^i := by
  induction l generalizing lo with
  | zero => simp [packRun]
  | succ j ih =>
    rw [packRun,ih,sum_range_succ',mul_sum]
    simp only [pow_zero,mul_one,Nat.add_zero]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [show lo+1+i=lo+(i+1) by omega,pow_succ]
    ring

theorem pack_run_append (bits lo l m : ℕ) :
    packRun bits lo (l+m) = packRun bits lo l + (packRun bits (lo+l) m <<< (52*l)) := by
  rw [pack_run_sum,pack_run_sum,pack_run_sum, sum_range_add,Nat.shiftLeft_eq]
  congr 1
  unfold radix
  rw [pow_mul, sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [Nat.add_assoc, pow_add]
  ring

def mergeDigits (l v w : ℕ) := v + (w <<< (52*l))

theorem merge_runs {bits lo l m v w : ℕ} (h1 : packRun bits lo l = v)
    (h2 : packRun bits (lo+l) m = w) :
    packRun bits lo (l+m) = mergeDigits l v w := by rw [pack_run_append,h1,h2,mergeDigits]

private lemma digit_sum_lt {N P : ℕ} (hN : N≤1000000) (hP : P≤N) :
    (∑ i ∈ range (P+1), primeDigit (sieve N) i)+1 < radix := by
  have hbound : ∀ i ∈ range (P+1), primeDigit (sieve N) i ≤ 320*packBase+1 := by
    intro i hi
    have hj : i≤1000000 := le_trans (Nat.lt_succ_iff.mp (mem_range.mp hi)) (hP.trans hN)
    have ht : logIndex i ≤ 320 := by
      change (i^16).log2 ≤ 320
      apply le_trans _ (by decide : (1000000^16).log2 ≤ 320)
      rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
      exact Nat.log_mono_right (Nat.pow_le_pow_left hj 16)
    unfold primeDigit
    split
    · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) 1
    · exact Nat.zero_le _
  have hsum : (∑ i ∈ range (P+1), primeDigit (sieve N) i) ≤ (P+1)*(320*packBase+1) := by
    simpa using sum_le_sum hbound
  have hp : P+1 ≤ 1000001 := by omega
  exact lt_of_le_of_lt (Nat.add_le_add_right (hsum.trans (Nat.mul_le_mul_right _ hp)) 1) (by decide)

theorem pack_bucket {N P d a T : ℕ} (hN : N≤1000000) (hP : P≤N) (hd : 0<d) (ha : a<d)
    (hT : packRun (sieve N) 0 (N+1) = T) :
    getBucket radix (T % radix^(P+1)) d a =
      ∑ p ∈ (range (P+1)).filter (fun p => p%d=a), primeDigit (sieve N) p := by
  have hfull : packedValue radix (range (N+1)) (primeDigit (sieve N)) id = T := by
    simpa [pack_run_sum,packedValue] using hT
  have hF := digit_sum_lt hN (le_refl N)
  have hPsum := digit_sum_lt hN hP
  have hset : (range (N+1)).filter (fun i => id i<P+1) = range (P+1) := by
    ext i; simp only [mem_filter,mem_range,id_eq]; omega
  rw [← hfull,truncate_digits (by decide : 0<radix) _ _ _ (by omega) _,hset]
  exact get_bucket_sum (by decide : 1<radix) hd ha _ _ hPsum

#print axioms GoldbachFinite.pack_bucket
end GoldbachFinite
