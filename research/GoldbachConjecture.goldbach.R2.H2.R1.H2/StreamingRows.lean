import PackedPrimes
import FiniteWindow

/-! Update a verified residue histogram when a block of fresh prime tags is
appended. The shift is reduced modulo the modulus of the progression. -/
namespace GoldbachFinite
open Finset

def nextCode (d l old block : ℕ) :=
  (old + block*radix^(l%d)) % (radix^d-1)

theorem rotate_radix (d l : ℕ) : radix^l ≡ radix^(l%d) [MOD radix^d-1] := by
  have h : radix^d ≡ 1 [MOD radix^d-1] :=
    ((Nat.modEq_iff_dvd' (Nat.pow_pos (by decide : 0<radix))).mpr (dvd_refl _)).symm
  calc
    _ = radix^(l%d)*(radix^d)^(l/d) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ radix^(l%d)*1^(l/d) [MOD radix^d-1] := Nat.ModEq.mul_left _ (h.pow _)
    _ = _ := by simp

theorem update_row_code {bits l m d old block new : ℕ}
    (hprev : packRun bits 0 l % (radix^d-1) = old)
    (hb : packRun bits l m = block) (hnum : nextCode d l old block = new) :
    packRun bits 0 (l+m) % (radix^d-1) = new := by
  rw [pack_run_append,zero_add,hb,Nat.shiftLeft_eq,show 2^(52*l)=radix^l by rw [pow_mul]; rfl]
  have hold : packRun bits 0 l ≡ old [MOD radix^d-1] := by
    rw [← hprev]
    exact (Nat.mod_modEq ..).symm
  have hc := hold.add ((rotate_radix d l).mul_left block)
  exact Eq.trans hc hnum

private lemma streaming_digit_sum_lt {N P : ℕ} (hN : N≤1000000) (hP : P≤N) :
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

theorem hist_from_code {N P d a bits code : ℕ} (hN : N≤1000000) (hP : P≤N) (hd : 0<d) (ha : a<d)
    (hmask : sieve N = bits) (hc : packRun bits 0 (P+1) % (radix^d-1) = code) :
    histSum P d a = (code % radix^(a+1))/radix^a := by
  subst bits
  have h := pack_bucket hN hP hd ha (T := packRun (sieve N) 0 (N+1)) rfl
  have ht : packRun (sieve N) 0 (N+1) % radix^(P+1) = packRun (sieve N) 0 (P+1) := by
    have hNsum : (∑ i ∈ range (N+1), primeDigit (sieve N) i)+1<radix := streaming_digit_sum_lt hN (le_refl N)
    simp only [pack_run_sum,zero_add]
    have hset : (range (N+1)).filter (fun i => id i<P+1) = range (P+1) := by
      ext i; simp only [mem_range,mem_filter,id_eq]; omega
    have ht := truncate_digits (by decide : 0<radix) (range (N+1)) (primeDigit (sieve N)) id (by omega) (P+1)
    rw [hset] at ht
    simpa only [packedValue,id_eq] using ht
  rw [ht] at h
  unfold getBucket at h
  rw [hc] at h
  rw [h]
  unfold histSum
  apply sum_congr rfl
  intro p hp
  have hpP := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
  simp only [primeTag,primeDigit,prime_test_spec (hpP.trans hP)]

#print axioms GoldbachFinite.update_row_code
#print axioms GoldbachFinite.hist_from_code
end GoldbachFinite
