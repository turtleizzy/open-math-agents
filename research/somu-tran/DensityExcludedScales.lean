import DensitySeedScale
import Practical

namespace SomuTran.Density.Excluded
open SomuTran.Density

/-- These are the ten residue classes outside the two universal obstructions. -/
def Available (n : ℕ) : Prop := n%12 ≠ 2 ∧ n%12 ≠ 11

private lemma small_root {a b n m : ℕ} [NeZero m] (hab : a=b+1)
    (hn : n%m=0 ∨ n%m=1) : 1 ≤ Nat.card (Roots a b n m) := by
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_pos_iff.2
  obtain h|h := hn
  · refine ⟨⟨0,?_⟩⟩
    rw [← ZMod.natCast_mod n m,h]
    simp
  · refine ⟨⟨1,?_⟩⟩
    rw [← ZMod.natCast_mod n m,h,hab]
    simp

private lemma seed {a b n : ℕ} (hab : a=b+1) (hn : Available n) :
    ∃ c : ℕ, (c=4 ∨ c=6) ∧ 1 ≤ Nat.card (Roots a b n c) := by
  by_cases h4 : n%4=0 ∨ n%4=1
  · exact ⟨4,Or.inl rfl,small_root hab h4⟩
  · have htab : ∀ r : Fin 12, (r:ℕ) ≠ 2 → (r:ℕ) ≠ 11 →
        (¬((r:ℕ)%4=0 ∨ (r:ℕ)%4=1)) → (r:ℕ)%3=0 ∨ (r:ℕ)%3=1 := by decide
    have h3 : n%3=0 ∨ n%3=1 := by
      have h := htab ⟨n%12,Nat.mod_lt _ (by decide)⟩ hn.1 hn.2
      simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 12),Nat.mod_mod_of_dvd n (by decide : 3 ∣ 12)] using h
        (by simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 12)] using h4)
    refine ⟨6,Or.inr rfl,?_⟩
    rw [show 6=2*3 by decide,roots_mul _ _ _ (by decide : Nat.Coprime 2 3)]
    exact Nat.mul_pos (small_root hab (by omega : n%2=0 ∨ n%2=1)) (small_root hab h3)

private lemma good_seed_coprime {s n p c : ℕ} (hc : c=4 ∨ c=6) (hg : Good s n p) :
    c.Coprime p := by
  have cprime (v : ℕ) (hv : 0 < v) (hlt : v < p) : v.Coprime p :=
    (hg.1.coprime_iff_not_dvd.2 fun h => hlt.not_ge (Nat.le_of_dvd hv h)).symm
  have h5 := hg.2.1
  rcases hc with rfl|rfl
  · exact cprime 4 (by decide) (by omega)
  · exact (cprime 2 (by decide) (by omega)).mul_left (cprime 3 (by decide) (by omega))

/-- Outside the two obstructed progressions, any sufficient product inflation from
good primes produces the specified number of ordinary polygonal representations. -/
theorem many_of_abundance {s n y K ℓ : ℕ} (hs : 4 ≤ s) (hbad : s%12=0 ∨ s%12=4)
    (hl : ℓ=5 ∨ ℓ=7) (hld : ℓ ∣ s-2) (hn : Available n) (hy : 1 ≤ y)
    (Q : Finset ℕ) (hQ : ∀ p∈Q,Good s n p ∧ p ≤ y)
    (hlo : 2*s*(7*y*∏ p∈Q,p)^2 < n)
    (habund : max (98*s) K*(∏ p∈Q,p) ≤ ∏ p∈Q,(p+1)) :
    ManyRepresentations s K n := by
  classical
  obtain ⟨t,rfl⟩ : ∃ t, s=4*t+4 := ⟨(s-4)/4,by omega⟩
  let a := 2*t+1
  let b := 2*t
  have hab : a=b+1 := rfl
  have hA : 4*t+4-2=2*a := by dsimp [a];omega
  have hB : 4*t+4-4=2*b := by dsimp [b];omega
  have pl : ℓ.Prime := by rcases hl with rfl|rfl <;> decide
  have hla : ℓ ∣ a := by
    rw [hA] at hld
    obtain h|h := pl.dvd_mul.1 hld
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · exact h
  obtain ⟨c,hc,hseed⟩ := seed hab hn
  have hcl : c.Coprime ℓ := by rcases hc with rfl|rfl <;> rcases hl with rfl|rfl <;> decide
  have hp : Nat.IsPractical c := by
    rcases hc with rfl|rfl
    · simpa using A373687.practical_dyadic (a:=2) (t:=1) (by decide) (by decide)
    · exact A373687.practical_two_pow_mul_three_pow (a:=1) (by decide) 1
  have hsum : ℓ ≤ (∑ d ∈ c.divisors,d)+1 := by
    rcases hc with rfl|rfl <;> rcases hl with rfl|rfl <;> decide +kernel
  have hy5 : 5 ≤ y := by
    by_contra! hybad
    have hnil : Q=∅ := Finset.eq_empty_iff_forall_notMem.2 fun p hp => by
      obtain ⟨hg,hpy⟩ := hQ p hp
      have := hg.2.1
      omega
    simp [hnil] at habund
    omega
  have hcy : c ≤ ℓ*y := by
    have hmul := Nat.mul_le_mul (by omega : 1 ≤ ℓ) hy5
    rcases hc with rfl|rfl <;> rcases hl with rfl|rfl <;> omega
  apply many_of_seed hs hA hB hab pl hla (by omega) hcl hp hsum hseed hy hcy Q
    (fun p hm => ⟨(hQ p hm).1,(hQ p hm).2,good_seed_coprime hc (hQ p hm).1⟩)
  · apply lt_of_le_of_lt _ hlo
    gcongr
    omega
  · apply le_trans _ habund
    apply Nat.mul_le_mul_right
    apply max_le_max_right
    rcases hl with rfl|rfl <;> nlinarith

end SomuTran.Density.Excluded

#print axioms SomuTran.Density.Excluded.many_of_abundance
