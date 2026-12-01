import InitialDivisors
import SeedBridge

namespace A167485
open Finset OMA.S_oeis_a167485

/-- Truncated subset-sum updates preserve the bits needed by the startup range. -/
private def reachBits : List ℕ → ℕ
  | [] => 1
  | p::ps =>
    let m := reachBits ps
    (m ||| (m <<< p)) % (2^700)

private lemma reachBits_sound (ps : List ℕ) (hd : ps.Nodup) {s : ℕ}
    (h : (reachBits ps).testBit s = true) : s ∈ ps.toFinset.subsetSum := by
  induction ps generalizing s with
  | nil =>
    have hs := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    simp [hs]
  | cons p ps ih =>
    obtain ⟨hp,hd⟩ := List.nodup_cons.mp hd
    simp only [reachBits,Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftLeft,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h.2 with h|⟨hle,h⟩
    · exact subsetSum_mono (subset_insert _ _) (ih hd h)
    · have hh := subset_sum_insert_add (p:=p) (by simpa using hp) (ih hd h)
      rwa [show p+(s-p)=s by omega] at hh

/-- The four modest prime bands are verified by trial primality and subset sums. -/
private def startupBases : List ℕ := [3,5,7,31]
private def windowList : ℕ → List ℕ
  | 3 => [3,5,7]
  | 5 => [5,7,11,13,17,19,23]
  | 7 => [7,11,13,17,19,23,29,31,37,41,43,47]
  | 31 => [31,37,41,43,47,53,59,61,67,71,73,79]
  | _ => []

private lemma window_valid : startupBases.all (fun b =>
    decide (2 ≤ b ∧ (windowList b).Nodup) &&
    (windowList b).all (fun p => decide (p.Prime ∧ b ≤ p ∧ p < b^2))) = true := by decide +kernel

private def bandMask (b : ℕ) := reachBits (windowList b) <<< 1
private def allMasks : List ℕ → ℕ
  | [] => 0
  | m::ms => m ||| allMasks ms

private lemma allMasks_sound (ms : List ℕ) {s : ℕ} (h : (allMasks ms).testBit s=true) :
    ∃ m ∈ ms, m.testBit s=true := by
  induction ms with
  | nil => simp [allMasks] at h
  | cons m ms ih =>
    simp only [allMasks,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨m,by simp,h⟩
    · obtain ⟨z,hz,hh⟩ := ih h
      exact ⟨z,by simp [hz],hh⟩

private def easyValues : List ℕ := [0,3,7,10,15,22,28]
private def easyMask (s : ℕ) := (1:ℕ) <<< s

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem startup_checked : (allMasks (startupBases.map bandMask ++ easyValues.map easyMask)
    ||| (1 <<< 2) ||| (1 <<< 5)) % (2^169) = 2^169-1 := by decide +kernel

theorem supported_initial {n : ℕ} (hn : 0 < n) (h : PrimeSupported n) :
    ∃ m : ℕ, 0 < m ∧ IsInitialDivisorSum m n := by
  obtain ⟨b,T,P,hb,hP,hs⟩ := h
  obtain ⟨S,hS,ht⟩ := mem_subsetSum_iff.mp hs
  obtain ⟨m,hm,hv⟩ := initial_of_prime_sum S hb (fun p hp => hP p (hS hp))
  exact ⟨m,hm,by rwa [show 1+∑ p ∈ S,p=n by omega] at hv⟩

private lemma extract_bit {n M : ℕ} (hn : n ≤ 168) (h2 : n ≠ 2) (h5 : n ≠ 5)
    (hc : (M ||| (1 <<< 2) ||| (1 <<< 5)) % (2^169) = 2^169-1) : M.testBit n=true := by
  have hb := congrArg (fun m : ℕ => m.testBit n) hc
  have skip (q : ℕ) (hq : n ≠ q) : ((1:ℕ) <<< q).testBit n = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨hh,h⟩ := he
    have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    omega
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
    show n < 169 by omega,decide_true,Bool.true_and,skip 2 h2,skip 5 h5,Bool.or_false] at hb
  exact hb

private lemma band_good {b n : ℕ} (hb : b ∈ startupBases) (hh : (bandMask b).testBit n=true) :
    ∃ m : ℕ, 0 < m ∧ IsInitialDivisorSum m n := by
  obtain ⟨hbv,hpv⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp window_valid b hb)
  obtain ⟨hb2,hnd⟩ := of_decide_eq_true hbv
  rw [bandMask,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨hpos,hre⟩ := hh
  apply supported_initial (by omega : 0 < n)
  refine ⟨b,b^2-1,(windowList b).toFinset,by
    have : 0 < b^2 := by positivity
    omega,?_,
    reachBits_sound _ hnd hre⟩
  intro q hq
  obtain ⟨hp,hl,hu⟩ := of_decide_eq_true (List.all_eq_true.mp hpv q (List.mem_toFinset.mp hq))
  exact ⟨hp,hl,by omega⟩

private lemma divisor_prefix_witness (m j : ℕ) (ds : List ℕ)
    (hd : m.divisors = ds.toFinset) (hnd : ds.Nodup) (hs : ds.Pairwise (· ≤ ·)) :
    IsInitialDivisorSum m ((ds.take j).sum) := by
  refine ⟨j,?_⟩
  rw [hd, (List.toFinset_sort (· ≤ ·) hnd).mpr hs]

private lemma easy_good {v n : ℕ} (hv : v ∈ easyValues) (hh : (easyMask v).testBit n=true) :
    ∃ m : ℕ, 0 < m ∧ IsInitialDivisorSum m n := by
  simp only [easyMask,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hh
  have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh.2
  obtain rfl : v=n := by omega
  simp only [easyValues,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,by decide,0,rfl⟩
  · exact ⟨2,by decide,divisor_prefix_witness 2 2 [1, 2] (by decide +kernel) (by decide) (by decide)⟩
  · exact ⟨4,by decide,divisor_prefix_witness 4 3 [1, 2, 4] (by decide +kernel) (by decide) (by decide)⟩
  · exact ⟨12,by decide,divisor_prefix_witness 12 4 [1, 2, 3, 4, 6, 12] (by decide +kernel) (by decide) (by decide)⟩
  · exact ⟨8,by decide,divisor_prefix_witness 8 4 [1, 2, 4, 8] (by decide +kernel) (by decide) (by decide)⟩
  · exact ⟨20,by decide,divisor_prefix_witness 20 5 [1, 2, 4, 5, 10, 20] (by decide +kernel) (by decide) (by decide)⟩
  · exact ⟨12,by decide,divisor_prefix_witness 12 6 [1, 2, 3, 4, 6, 12] (by decide +kernel) (by decide) (by decide)⟩

private theorem startup_small {n : ℕ} (hn : n ≤ 168) (h2 : n ≠ 2) (h5 : n ≠ 5) :
    ∃ m : ℕ, 0 < m ∧ IsInitialDivisorSum m n := by
  let ms := startupBases.map bandMask ++ easyValues.map easyMask
  have hb : (allMasks ms).testBit n=true := extract_bit (M:=allMasks ms) hn h2 h5 startup_checked
  obtain ⟨z,hz,hh⟩ := allMasks_sound (s:=n) ms hb
  have belong : z ∈ startupBases.map bandMask ∨ z ∈ easyValues.map easyMask := List.mem_append.mp hz
  rcases belong with hb|he
  · obtain ⟨b,hb,he⟩ : ∃ b ∈ startupBases, bandMask b=z := List.mem_map.mp hb
    apply band_good (n:=n) (b:=b) hb
    rw [he]
    exact hh
  · obtain ⟨v,hv,hz⟩ : ∃ v ∈ easyValues, easyMask v=z := List.mem_map.mp he
    apply easy_good (n:=n) (v:=v) hv
    rw [hz]
    exact hh

private lemma band31_interval (s : ℕ) (hl : 167 ≤ s) (hu : s ≤ 167+328) :
    s ∈ (windowList 31).toFinset.subsetSum := by
  have hc : (reachBits (windowList 31) >>> 167) % (2^329) = 2^329-1 := by decide +kernel
  have h := congrArg (fun k : ℕ => k.testBit (s-167)) hc
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
    show s-167<329 by omega,decide_true,Bool.true_and] at h
  rw [show 167+(s-167)=s by omega] at h
  exact reachBits_sound _ (by decide +kernel) h

/-- After the twelve primes from 31 through 79 give a run of 329 consecutive sums,
the primes through 373 extend it beyond the first large seed. -/
theorem startup {n : ℕ} (hn : n ≤ 11614) (h2 : n ≠ 2) (h5 : n ≠ 5) :
    ∃ m : ℕ, 0 < m ∧ IsInitialDivisorSum m n := by
  by_cases hs : n ≤ 168
  · exact startup_small hs h2 h5
  let P := (windowList 31).toFinset
  let Q := (Ioc 79 373).filter Nat.Prime
  have hP : (windowList 31).all (fun p => decide (p.Prime ∧ 31 ≤ p ∧ p ≤ 79)) = true := by decide
  have props {p : ℕ} (hp : p ∈ P) : p.Prime ∧ 31 ≤ p ∧ p ≤ 79 :=
    of_decide_eq_true (List.all_eq_true.mp hP p (List.mem_toFinset.mp hp))
  have hsum : (∑ p ∈ Q,p) = 11548 := by decide +kernel
  have hS := extend_primes P 79 373 167 328 (by decide) (by decide) (fun _ h => (props h).2.2)
    band31_interval (n-1) (by omega) (by change n-1 ≤ 167+328+∑ p ∈ Q,p;rw [hsum];omega)
  apply supported_initial (by omega : 0 < n)
  refine ⟨31,373,P ∪ Q,by decide,?_,hS⟩
  intro p hp
  rcases mem_union.mp hp with h|h
  · obtain ⟨hp,hl,hu⟩ := props h
    exact ⟨hp,hl,by omega⟩
  · obtain ⟨hmem,hp⟩ := mem_filter.mp h
    have h' := mem_Ioc.mp hmem
    exact ⟨hp,by omega,h'.2⟩

end A167485
