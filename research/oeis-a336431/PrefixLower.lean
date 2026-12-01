import PrefixPracticals
import FourRepresentations
import Finite
import SingletonUpper

namespace A336431
open OMA.S_oeis_a336431 A373687

private def practicalBits := spreadBits 1 prefixPracticals
private def indices := (List.range 181).map fun t => (t:ℤ)-90

/-- The two bitsets record the existence of one and of two distinct indices. -/
private def witnessMasks : List ℤ → ℕ × ℕ
  | [] => (0,0)
  | k::ks =>
    let tail := witnessMasks ks
    let added := practicalBits <<< (H k).toNat
    (added ||| tail.1, (added &&& tail.1) ||| tail.2)

private lemma shift_sound {k : ℤ} {n : ℕ}
    (h : (practicalBits <<< (H k).toNat).testBit n = true) : k ∈ heptagonalIndices n := by
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨p,hp,hpn,hbit⟩ := spreadBits_sound (xs:=prefixPracticals) h.2
  have h0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit
  have hpz := prefix_practical hp
  have hsum : n=p+(H k).toNat := by omega
  refine ⟨p,⟨hpz.1,fun s hs => hpz.2 s hs⟩,?_⟩
  have := congrArg (fun t : ℕ => (t:ℤ)) hsum
  change (n:ℤ) = p + H k
  simpa only [Nat.cast_add,Int.toNat_of_nonneg (hept_nonneg k)] using this

private lemma masks_sound (ks : List ℤ) (hd : ks.Nodup) (n : ℕ) :
    ((witnessMasks ks).1.testBit n=true → ∃ k ∈ ks, k ∈ heptagonalIndices n) ∧
    ((witnessMasks ks).2.testBit n=true → ∃ x ∈ ks, ∃ y ∈ ks,
      x ≠ y ∧ x ∈ heptagonalIndices n ∧ y ∈ heptagonalIndices n) := by
  induction ks with
  | nil => simp [witnessMasks]
  | cons k ks ih =>
    obtain ⟨hk,hks⟩ := List.nodup_cons.mp hd
    obtain ⟨ih1,ih2⟩ := ih hks
    simp only [witnessMasks,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    constructor
    · rintro (h|h)
      · exact ⟨k,by simp,shift_sound h⟩
      · obtain ⟨i,hi,hw⟩ := ih1 h
        exact ⟨i,by simp [hi],hw⟩
    · rintro (⟨ha,hb⟩|ht)
      · obtain ⟨i,hi,hw⟩ := ih1 hb
        exact ⟨k,by simp,i,by simp [hi],fun he => hk (he ▸ hi),shift_sound ha,hw⟩
      · obtain ⟨i,hi,j,hj,hij,hwi,hwj⟩ := ih2 ht
        exact ⟨i,by simp [hi],j,by simp [hj],hij,hwi,hwj⟩

private def singletonBits := spreadBits 1 singletonList

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private lemma mask_once : ((witnessMasks indices).1 ||| 1) % (2^20001) = 2^20001-1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private lemma mask_twice : ((witnessMasks indices).2 ||| singletonBits ||| 1) % (2^20001) =
    2^20001-1 := by decide +kernel

lemma prefix_lower {n : ℕ} (hn : 0 < n) (hu : n ≤ 20000) :
    0 < (heptagonalIndices n).ncard ∧ (n ∉ singletons → 2 ≤ (heptagonalIndices n).ncard) := by
  have hone : Nat.testBit 1 n=false := Bool.eq_false_iff.mpr
    (fun h => hn.ne' (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
  have h1 := congrArg (fun b : ℕ => b.testBit n) mask_once
  have h2 := congrArg (fun b : ℕ => b.testBit n) mask_twice
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    show n<20001 by omega,decide_true,Bool.true_and,hone,Bool.or_false,Bool.or_eq_true] at h1 h2
  have hs := masks_sound indices (by decide +kernel) n
  obtain ⟨k,_,hk⟩ := hs.1 h1
  refine ⟨(Set.ncard_pos (finite_indices n)).mpr ⟨k,hk⟩,?_⟩
  intro hns
  have h0 : singletonBits.testBit n ≠ true := by
    intro hb
    obtain ⟨s,hm,hle,hh⟩ := spreadBits_sound (xs:=singletonList) hb
    have hzero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh
    have heq : n=s := by omega
    exact hns (heq ▸ mem_singletonList.mp hm)
  obtain ⟨a,_,b,_,hneq,ha,hb⟩ := hs.2 (h2.resolve_right h0)
  have hsub : (({a,b}:Finset ℤ):Set ℤ) ⊆ heptagonalIndices n := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> assumption
  have hcard := Set.ncard_le_ncard hsub (finite_indices n)
  rwa [Set.ncard_coe_finset,Finset.card_pair hneq] at hcard

end A336431
