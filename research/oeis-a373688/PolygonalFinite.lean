import Finite

/-! # A finite practical-number certificate for two polygonal summands -/

namespace PolygonalFinite
open A373687

private def seeds : List (ℕ × ℕ × ℕ) :=
  [(1, 0, 1), (2, 0, 1), (1, 1, 1), (3, 0, 1), (2, 1, 1), (4, 0, 1), (1, 2, 1), (2, 0, 5), (3, 1, 1), (2, 0, 7), (1, 1, 5), (5, 0, 1), (2, 2, 1), (3, 0, 5), (1, 1, 7), (4, 1, 1), (1, 3, 1), (3, 0, 7), (2, 1, 5), (6, 0, 1), (1, 1, 11), (3, 2, 1), (1, 1, 13), (4, 0, 5), (2, 1, 7), (3, 0, 11), (1, 2, 5), (5, 1, 1), (3, 0, 13), (2, 3, 1), (4, 0, 7), (3, 1, 5), (1, 2, 7), (7, 0, 1), (2, 1, 11), (4, 2, 1), (2, 1, 13), (5, 0, 5), (1, 4, 1), (3, 1, 7), (4, 0, 11), (2, 2, 5), (6, 1, 1), (1, 2, 11), (2, 1, 17), (4, 0, 13), (3, 3, 1), (5, 0, 7), (2, 1, 19), (1, 2, 13), (4, 1, 5), (2, 2, 7), (8, 0, 1), (3, 1, 11), (1, 3, 5), (4, 0, 17), (2, 1, 23), (5, 2, 1), (2, 1, 25), (4, 0, 19), (1, 2, 17), (3, 1, 13), (6, 0, 5), (2, 4, 1), (4, 1, 7), (1, 2, 19), (2, 1, 29), (5, 0, 11), (3, 2, 5), (4, 0, 23), (1, 3, 7), (7, 1, 1), (2, 2, 11), (4, 0, 25), (3, 1, 17), (1, 2, 23), (5, 0, 13), (4, 3, 1), (6, 0, 7), (1, 2, 25), (3, 1, 19), (4, 0, 29), (2, 2, 13), (5, 1, 5), (1, 5, 1), (4, 0, 31), (3, 2, 7), (9, 0, 1)]

private def numbers := 1 :: seeds.map (fun (a,b,t) => 2^a*3^b*t)

private theorem practical {p : ℕ} (hp : p ∈ numbers) : 0 < p ∧ Nat.IsPractical p := by
  simp only [numbers, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨⟨a,b,t⟩,hc,rfl⟩
  · exact ⟨by decide, by simpa using practical_dyadic (a := 0) (t := 1) (by decide) (by decide)⟩
  · have h : seeds.all (fun (a,b,t) => decide (1 ≤ a ∧ 0 < t ∧
        t ≤ (∑ d ∈ (2^a * 3^b).divisors, d) + 1)) = true := by decide +kernel
    obtain ⟨ha,ht,hb⟩ := of_decide_eq_true (List.all_eq_true.mp h (a,b,t) hc)
    exact ⟨by positivity, practical_family ha ht hb⟩

def fullMask (shape : ℕ → ℕ) (K : ℕ) :=
  let shifts := (List.range K).map shape
  spreadBits (spreadBits (spreadBits 1 numbers) shifts) shifts

theorem range_by_mask (shape : ℕ → ℕ) (K B : ℕ)
    (hmask : (fullMask shape K ||| 1) % (2^(B+1)) = 2^(B+1)-1)
    (n : ℕ) (hn : 0<n) (hlim : n≤B) :
    ∃ p k l : ℕ, 0<p ∧ Nat.IsPractical p ∧ n=p+shape k+shape l := by
  have hh := congrArg (fun m : ℕ => m.testBit n) hmask
  have hone : Nat.testBit 1 n = false := by
    apply Bool.eq_false_iff.mpr
    exact fun h => hn.ne' (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    show n<B+1 by omega, decide_true, Bool.true_and, hone, Bool.or_false] at hh
  let shifts := (List.range K).map shape
  obtain ⟨y,hy,hyn,h1⟩ := spreadBits_sound (xs := shifts) hh
  obtain ⟨x,hx,hxn,h2⟩ := spreadBits_sound (xs := shifts) h1
  obtain ⟨p,hp,hpn,hm⟩ := spreadBits_sound (xs := numbers) h2
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hy
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
  have ht := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hm
  exact ⟨p,k,l,(practical hp).1,(practical hp).2,by omega⟩

def residueMask (shape : ℕ → ℕ) (K M : ℕ) :=
  let shifts := (List.range K).map fun k => shape k % M
  let mask := spreadBits (spreadBits 1 shifts) shifts
  (mask ||| (mask >>> M)) % 2^M

/-- Given a complete bitmap of residues, recover the two indices from the shifts. -/
theorem indices_by_mask (shape : ℕ → ℕ) (K M : ℕ) (hM : 0<M)
    (hall : residueMask shape K M = 2^M-1) (n : ℕ) : ∃ k l : ℕ,
    k < K ∧ l < K ∧ shape k + shape l ≡ n [MOD M] := by
  let shifts := (List.range K).map fun k => shape k % M
  let mask := spreadBits (spreadBits 1 shifts) shifts
  have hh := congrArg (fun p : ℕ => p.testBit (n%M)) hall
  simp only [residueMask, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Nat.mod_lt _ hM, decide_true, Bool.true_and, Bool.or_eq_true] at hh
  have get (r : ℕ) (hr : r ≡ n [MOD M]) (h : mask.testBit r = true) : ∃ k l : ℕ,
      k < K ∧ l < K ∧ shape k + shape l ≡ n [MOD M] := by
    obtain ⟨y,hy,hyr,h1⟩ := spreadBits_sound (xs := shifts) h
    obtain ⟨x,hx,hxr,h2⟩ := spreadBits_sound (xs := shifts) h1
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hy
    have h0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h2
    have heq : shape k % M + shape l % M = r := by omega
    exact ⟨k,l,List.mem_range.mp hk,List.mem_range.mp hl, ((Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _).symm).trans (heq ▸ hr)⟩
  rcases hh with h|h
  · exact get _ (Nat.mod_modEq _ _) h
  · exact get _ (by simp [Nat.ModEq]) h

theorem short_by_mask (shape : ℕ → ℕ) (K M w : ℕ) (hM : 0<M) (hb : w*(K-1)<M)
    (hall : residueMask shape K M = 2^M-1) (n : ℕ) : ∃ k l : ℕ,
    w*k < M ∧ w*l < M ∧ shape k + shape l ≡ n [MOD M] := by
  obtain ⟨k,l,hk,hl,h⟩ := indices_by_mask shape K M hM hall n
  have size (x : ℕ) (hx : x<K) := lt_of_le_of_lt (Nat.mul_le_mul_left w (by omega : x ≤ K-1)) hb
  exact ⟨k,l,size k hk,size l hl,h⟩

end PolygonalFinite
