import Dec27CRChordLocal
import Dec27CRSplitAllocation

/-! A fixed pair of parameters supports a complete progression in
the third parameter. The two marks of the resulting pencil are coprime. -/
namespace ThreeCubesResearch.CubicReturn.Chord
open CubeFactor

variable {M : ℕ} {s u h n t e : ℤ}

theorem liftClasses (M : ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) :
    ∃ x P : ℤ, 0≤x ∧ 0<P ∧ ∀ i : ℤ, ∀ p : ℕ, p.Prime → p≤M →
      x+P*i ≡ a p [ZMOD (p:ℤ)^(k p+1)] :=
  CRSplit.patch M (fun p z => z ≡ a p [ZMOD (p:ℤ)^(k p+1)])
    (fun p _ _ => ⟨a p,k p+1,fun _ hz => hz⟩)

theorem no_unit (hu : 2≤u) : 1-u^6 ≠ 0 := by
  have hi := pow_le_pow_left₀ (by decide : (0:ℤ)≤2) hu 6
  norm_num at hi
  omega

theorem extend (h₉ : Good9 (↑(t+1))) (he : e=1 ∨ e= -1) (hM : 0<M) :
    ∃ s u a B : ℤ, 0<e*s ∧ 2≤u ∧ 0≤a ∧ 0<B ∧ ∀ i : ℤ,
      let h := a+B*i
      value s u h ≡ 4*t [ZMOD M] ∧ Even (s+gap s u h) ∧
        IsCoprime (1-u^6) (mark s u h) := by
  let k (p : ℕ) := M.factorization p
  let N := max 2 M
  have localSeed (p : ℕ) : ∃ S U H : ℤ, p.Prime → Seed t p (k p) S U H := by
    by_cases hp : p.Prime
    · obtain ⟨S,U,H,g⟩ := seed h₉ hp (k p)
      exact ⟨S,U,H,fun _ => g⟩
    exact ⟨0,0,0,fun h => (hp h).elim⟩
  choose S U H g using localSeed
  obtain ⟨s₀,P,hs₀,hP,es⟩ := liftClasses N S k
  obtain ⟨u₀,Q,hu₀,hQ,eu⟩ := liftClasses N U k
  obtain ⟨r,hr⟩ : ∃ r : ℤ, 0<e*(s₀+P*r) := by
    rcases he with rfl|rfl
    · exact ⟨1,by nlinarith⟩
    · exact ⟨-(s₀+1),by nlinarith [mul_nonneg hs₀ (show 0≤P-1 by omega)]⟩
  let s := s₀+P*r
  let u := u₀+Q*2
  have hu : 2≤u := by unfold u;omega
  let J (p : ℕ) := if p≤N then H p else -u
  let L := max N (1-u^6).natAbs
  obtain ⟨a,B,ha,hB,eh⟩ := liftClasses L J k
  refine ⟨s,u,a,B,hr,hu,ha,hB,?_⟩
  intro i
  let h := a+B*i
  have branch (p : ℕ) (hp : p.Prime) (hl : p≤N) : Seed t p (k p) s u h := by
    apply (g p hp).move (es r p hp hl) (eu 2 p hp hl)
    simpa [J,hl] using eh i p hp (hl.trans (le_max_left _ _))
  refine ⟨CRSplit.assemble hM (fun p pp pd => (branch p pp
    ((Nat.le_of_dvd hM pd).trans (le_max_right _ _))).hit),
    (branch 2 Nat.prime_two (le_max_left _ _)).par rfl,?_⟩
  apply CRSplit.coprime_of_prime
  intro p pp pd
  by_cases hl : p≤N
  · exact (branch p pp hl).unit
  have hn : (1-u^6).natAbs≠0 := by have := no_unit hu; omega
  have hp : p∣(1-u^6).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr pd
  have hL : p≤L := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp).trans (le_max_right _ _)
  have eq : h ≡ -u [ZMOD p] := by
    simpa [J,hl] using (eh i p pp hL).of_dvd (dvd_pow_self (p:ℤ) (by omega : k p+1≠0))
  have em := (congr (Int.ModEq.refl s) (Int.ModEq.refl u) eq).2.2
  rw [show mark s u (-u)=1 by unfold mark center; ring] at em
  exact fun d => (Nat.prime_iff_prime_int.mp pp).not_isUnit (isUnit_of_dvd_one (em.dvd_iff.mp d))

#print axioms liftClasses
#print axioms no_unit
#print axioms extend

end ThreeCubesResearch.CubicReturn.Chord
