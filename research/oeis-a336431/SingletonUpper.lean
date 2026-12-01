import AnnularCover

namespace A336431
open OMA.S_oeis_a336431

/-- Every practical number has enough small divisors to represent each integer
below it using only divisors of at most that size. -/
private theorem small_divisors_necessary {t : ℕ} (ht : isPractical t) (s : ℕ) (hs : s ≤ t) :
    s ≤ ∑ d ∈ (Finset.range (s+1)).filter (· ∣ t), d := by
  obtain ⟨u,hu,hv⟩ := ht.2 s hs
  rw [hv]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    have hle := Finset.single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.dvd_of_mem_divisors (hu hd)⟩
  · simp

private def passes (t : ℕ) : Bool :=
  decide (0 < t) && [2,4,8,16,32,43,64,91].all fun s =>
    decide (s ≤ t → s ≤ ∑ d ∈ (Finset.range (s+1)).filter (· ∣ t), d)

private lemma passes_necessary {t : ℕ} (ht : isPractical t) : passes t=true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨decide_eq_true ht.1,List.all_eq_true.mpr fun s _ =>
    decide_eq_true (small_divisors_necessary ht s)⟩

private def admissible (n : ℕ) := ((Finset.range 129).image (fun i : ℕ => (i:ℤ)-64)).filter fun k =>
  passes ((n:ℤ)-H k).toNat

private lemma admissible_mem {n : ℕ} (hn : n ≤ 5591) {k : ℤ} (hk : k ∈ heptagonalIndices n) :
    k ∈ admissible n := by
  obtain ⟨t,ht,hk⟩ := hk
  change (n:ℤ) = t+H k at hk
  have hb : (n:ℤ) ≤ 5591 := by exact_mod_cast hn
  have hs := twice_heptagonal k
  have hkl : -64 ≤ k := by
    by_contra! h
    nlinarith only [hs,hk,h,hb,sq_nonneg (k+64),Int.natCast_nonneg t]
  have hku : k ≤ 64 := by
    by_contra! h
    nlinarith only [hs,hk,h,hb,sq_nonneg (k-64),Int.natCast_nonneg t]
  refine Finset.mem_filter.mpr ⟨?_,?_⟩
  · exact Finset.mem_image.mpr ⟨(k+64).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · rw [show (n:ℤ)-H k=t by omega,Int.toNat_natCast]
    exact passes_necessary ht

def singletonList : List ℕ := [
  1,3,4,7,10,11,14,18,23,26,27,44,51,53,65,68,77,80,92,125,143,170,179,182,
  185,191,206,296,362,383,425,437,674,1340,1622,2273,2558,3167,5591]

lemma mem_singletonList {n : ℕ} : n ∈ singletonList ↔ n ∈ singletons := by
  have h : singletonList.toFinset = singletons := by decide +kernel
  rw [←h, List.mem_toFinset]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private lemma singleton_bounds : singletonList.all (fun n =>
    decide (n ≤ 5591 ∧ (admissible n).card ≤ 1)) = true := by decide +kernel

theorem singleton_upper {n : ℕ} (hn : n ∈ singletons) : (heptagonalIndices n).ncard ≤ 1 := by
  obtain ⟨hlim,hcard⟩ := of_decide_eq_true (List.all_eq_true.mp singleton_bounds n (mem_singletonList.mpr hn))
  exact (Set.ncard_le_ncard (fun _ h => admissible_mem hlim h) (admissible n).finite_toSet).trans
    (by rwa [Set.ncard_coe_finset])

end A336431
