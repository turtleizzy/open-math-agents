import Dec27CRMixedBase

/-! One unbounded progression of sections, chosen before the modulus. -/
namespace ThreeCubesResearch.CRMixed

structure Plan (n b : ℤ) : Prop where
  odd : Odd b
  at2 : 2∣n → B b ≡ n [ZMOD 8]
  at3 : ¬9∣n → 3∣b
  at9 : 9∣n → b ≡ 1 [ZMOD 9]
  at7 : ¬7∣n → 7∣b
  level : ∀ p : ℕ, p.Prime → 5≤p → (p:ℤ)∣n → b ≡ 1 [ZMOD p]

private theorem first (n : ℤ) :
    ∃ a : ℤ, a%2=1 ∧ (2∣n → a^6 ≡ 1-4*n [ZMOD 32]) := by
  by_cases h : 2∣n
  · have t : n%8=0 ∨ n%8=2 ∨ n%8=4 ∨ n%8=6 := by omega
    unfold Int.ModEq
    rcases t with e|e|e|e
    · exact ⟨1,by norm_num;omega⟩
    · exact ⟨3,by norm_num;omega⟩
    · exact ⟨7,by norm_num;omega⟩
    · exact ⟨5,by norm_num;omega⟩
  exact ⟨1,by decide,fun d => (h d).elim⟩

theorem progression {n : ℤ} (hn : n≠0) :
    ∃ x P : ℤ, 1<x ∧ 0<P ∧ ∀ i : ℤ, Plan n (x+P*i) := by
  obtain ⟨a,ha,he⟩ := first n
  let c (p : ℕ) : ℤ := if p=2 then a else if p=3 then (if 9∣n then 1 else 0)
    else if p=7 then (if 7∣n then 1 else 0) else 1
  let N := max 7 n.natAbs
  let Q (p : ℕ) (b : ℤ) := b ≡ c p [ZMOD (p:ℤ)^5]
  obtain ⟨z,P,hz,hp,hall⟩ := CRSplit.patch N Q (fun p _ _ => ⟨c p,5,fun _ h => h⟩)
  refine ⟨z+2*P,P,by omega,hp,?_⟩
  intro i
  rw [show z+2*P+P*i=z+P*(i+2) by ring]
  let b := z+P*(i+2)
  have q (p : ℕ) (pr : p.Prime) (bd : p≤N) : b ≡ c p [ZMOD p] :=
    (hall (i+2) p pr bd).of_dvd (dvd_pow_self _ (by decide))
  have q2 : b ≡ a [ZMOD 32] := by
    simpa [Q,c] using hall (i+2) 2 Nat.prime_two (by unfold N;omega)
  have q9 : b ≡ (if 9∣n then 1 else 0) [ZMOD 9] :=
    (show b ≡ (if 9∣n then 1 else 0) [ZMOD 243] by
      simpa [Q,c] using hall (i+2) 3 Nat.prime_three (by unfold N;omega)).of_dvd (by decide)
  have q7 : b ≡ (if 7∣n then 1 else 0) [ZMOD 7] := by
    simpa [c] using q 7 (by decide) (by unfold N;omega)
  have odd : Odd b := by
    unfold Int.ModEq at q2
    exact ⟨b/2,by omega⟩
  refine ⟨odd,?_,?_,?_,?_,?_⟩
  · intro dv
    have u := ((q2.pow 6).trans (he dv)).dvd
    have v := four odd
    change B b ≡ n [ZMOD 8]
    unfold Int.ModEq
    omega
  · intro dv
    rw [if_neg dv] at q9
    exact Int.modEq_zero_iff_dvd.mp (q9.of_dvd (by decide : (3:ℤ)∣9))
  · intro dv
    rwa [if_pos dv] at q9
  · intro dv
    rw [if_neg dv] at q7
    exact Int.modEq_zero_iff_dvd.mp q7
  · intro p pr gt dv
    have pd : p∣n.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr dv
    have bd : p≤N := (Nat.le_of_dvd (by omega) pd).trans (le_max_right _ _)
    by_cases h7 : p=7
    · subst p
      rw [if_pos (show 7∣n by simpa using dv)] at q7
      exact q7
    simpa [c,show p≠2 by omega,show p≠3 by omega,h7] using q p pr bd

#print axioms progression
end ThreeCubesResearch.CRMixed
