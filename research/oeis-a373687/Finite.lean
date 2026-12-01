import Mathlib
import Practical

namespace A373687

/-- Bitset of all sums of a listed shift and a value encoded by `mask`. -/
def spreadBits (mask : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (mask <<< x) ||| spreadBits mask xs

theorem spreadBits_sound {mask n : ℕ} {xs : List ℕ}
    (h : (spreadBits mask xs).testBit n = true) :
    ∃ x ∈ xs, x ≤ n ∧ mask.testBit (n-x) = true := by
  induction xs with
  | nil => simp [spreadBits] at h
  | cons x xs ih =>
    simp only [spreadBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hx | hx
    · exact ⟨x, by simp, hx⟩
    · obtain ⟨y,hy,hrest⟩ := ih hx
      exact ⟨y, by simp [hy], hrest⟩

/-- Each pair (a,t) certifies the practical number 2^a t. -/
private def smallCores : List (ℕ × ℕ) :=
  [(1, 1), (2, 1), (1, 3), (3, 1), (2, 3), (4, 1), (2, 5), (3, 3), (2, 7), (5, 1), (3, 5), (4, 3), (3, 7), (6, 1), (3, 9), (4, 5), (3, 11), (5, 3), (3, 13), (4, 7), (3, 15), (7, 1), (4, 9), (5, 5), (4, 11), (6, 3), (4, 13), (5, 7), (4, 15), (8, 1), (4, 17), (5, 9), (4, 19), (6, 5), (4, 21), (5, 11), (4, 23), (7, 3), (4, 25), (5, 13), (4, 27), (6, 7), (4, 29), (5, 15), (4, 31), (9, 1)]

private def seedNumbers := 1 :: smallCores.map (fun (a,t) => 2^a*t)

private lemma seed_practical {p : ℕ} (hp : p ∈ seedNumbers) : 0<p ∧ Nat.IsPractical p := by
  simp only [seedNumbers, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨⟨a,t⟩,ht,rfl⟩
  · refine ⟨by decide,?_⟩
    intro m hm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · exact zero_mem_subsetSums _
    · exact ⟨{1}, by simp, by simp⟩
  · have h : smallCores.all (fun (i,j) => decide (0 < i ∧ 0 < j ∧
        j ≤ (∑ d ∈ (2^i : ℕ).divisors, d) + 1)) = true := by decide +kernel
    have ⟨ha,hpos,hbound⟩ := of_decide_eq_true (List.all_eq_true.mp h (a,t) ht)
    refine ⟨by positivity, ?_⟩
    simpa using (practical_family (a := a) (b := 0) (t := t) ha hpos (by simpa using hbound))

private def smallPentagons := (List.range 408).map fun k => k*(3*k-1)/2

private def fullBits :=
  let first := spreadBits 1 seedNumbers
  spreadBits (spreadBits first smallPentagons) smallPentagons

/-- Two bitset convolutions certify representations throughout the finite range. -/
theorem finite_representations {n : ℕ} (hn : 0 < n) (hlim : n ≤ 248832) :
    ∃ p k l : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n = p + k*(3*k-1)/2 + l*(3*l-1)/2 := by
  have hmask : (fullBits ||| 1) % (2^248833) = 2^248833-1 := by decide +kernel
  have hh := congrArg (fun m : ℕ => m.testBit n) hmask
  have hone : Nat.testBit 1 n = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact hn.ne' (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    show n < 248833 by omega, decide_true, Bool.true_and,
    hone,
    Bool.or_false] at hh
  clear hmask
  obtain ⟨y,hy,hyn,h1⟩ := spreadBits_sound (xs := smallPentagons) hh
  obtain ⟨x,hx,hxn,h2⟩ := spreadBits_sound (xs := smallPentagons) h1
  obtain ⟨p,hp,hpn,hm⟩ := spreadBits_sound (xs := seedNumbers) h2
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hy
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
  have ht := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hm
  exact ⟨p,k,l,(seed_practical hp).1,(seed_practical hp).2,by omega⟩

end A373687
