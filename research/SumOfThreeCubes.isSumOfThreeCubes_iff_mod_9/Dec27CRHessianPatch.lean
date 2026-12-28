import Dec27CRHessianSeed

/-! A single integral Hessian chart avoiding any finite set of primes
    outside three, with exactly matched valuations at three. -/
namespace ThreeCubesResearch.CRHessian.Chart
open CRSplit

structure Sample (m b r : ℤ) (N : ℕ) : Prop where
  nz : ¬3∣b
  good : Good (m*b^3) r
  div : base (m*b^3) ∣ r
  clean : ∀ l : ℕ, l.Prime → l≤N → l≠3 →
    ¬(l:ℤ) ∣ b ∧ ¬(l:ℤ) ∣ w (m*b^3) r ∧ ¬(l:ℤ)∣g (m*b^3) r

theorem choose_b (m : ℤ) (N : ℕ) :
    ∃ b : ℤ, ¬3∣b ∧ Seed (m*b^3) ∧ ∀ l : ℕ, l.Prime → l≤N → l≠3 →
      ¬(l:ℤ)∣b ∧ ¬(l:ℤ)∣g (m*b^3) 0 := by
  let Q (l : ℕ) (b : ℤ) : Prop :=
    (l=3 → (¬3∣b) ∧ Seed (m*b^3)) ∧
    (l≠3 → (¬(l:ℤ)∣b) ∧ ¬(l:ℤ)∣g (m*b^3) 0)
  have step (l : ℕ) (hl : l.Prime) (_ : l≤N+3) :
      ∃ a : ℤ, ∃ k : ℕ, ∀ i : ℤ, i ≡ a [ZMOD (l:ℤ)^k] → Q l i := by
    by_cases h : l=3
    · subst l
      obtain ⟨a,ha,e⟩ := three_class m
      refine ⟨a,7,fun i hi => ⟨fun _ => ⟨?_,seed_congr hi e⟩,by simp⟩⟩
      exact mt (hi.of_dvd (show (3:ℤ)∣(↑(3:ℕ):ℤ)^7 by decide)).dvd_iff.mp ha
    obtain ⟨a,ha,e⟩ := signed m hl h
    refine ⟨a,1,?_⟩
    rw [pow_one]
    intro i hi
    have eq := (residue ((hi.pow 3).mul_left m) (Int.ModEq.refl (0:ℤ))).2.2.2
    exact ⟨fun z => (h z).elim,fun _ => ⟨mt hi.dvd_iff.mp ha,mt eq.dvd_iff.mp e⟩⟩
  obtain ⟨x,P,_,_,all⟩ := patch (N+3) Q step
  obtain ⟨a,b⟩ := (all 0 3 Nat.prime_three (by omega)).1 rfl
  exact ⟨_,a,b,fun l hl bound => (all 0 l hl (by omega)).2⟩

theorem sample (m : ℤ) (N : ℕ) :
    ∃ b r : ℤ, Sample m b r N := by
  obtain ⟨b,hb,e,hall⟩ := choose_b m N
  let f := m*b^3
  obtain ⟨z,hz⟩ := choose_r e
  let Q (l : ℕ) (i : ℤ) : Prop :=
    (l=3 → i ≡ z [ZMOD 2187]) ∧ (l≠3 → i ≡ 0 [ZMOD l])
  have step (l : ℕ) (_ : l.Prime) (_ : l≤N+3) :
      ∃ a : ℤ, ∃ k : ℕ, ∀ i : ℤ, i ≡ a [ZMOD (l:ℤ)^k] → Q l i := by
    by_cases h : l=3
    · subst l
      exact ⟨z,7,fun _ i => ⟨fun _ => i,by simp⟩⟩
    exact ⟨0,1,fun _ i => ⟨fun e => (h e).elim,fun _ => by simpa using i⟩⟩
  obtain ⟨x,P,_,_,all⟩ := patch (N+3) Q step
  let i := x+P*0
  refine ⟨b,base f*i,hb,hz i ((all 0 3 Nat.prime_three (by omega)).1 rfl),
    dvd_mul_right _ _,?_⟩
  intro l hl bound ne
  obtain ⟨bl,gl⟩ := hall l hl bound ne
  have eq : base f*i ≡ 0 [ZMOD l] := by
    simpa [i] using (((all 0 l hl (by omega)).2 ne).mul_left (base f))
  obtain ⟨_,_,ew,eg⟩ := residue (Int.ModEq.refl f) eq
  have one : w f 0=1 := by unfold w; ring
  rw [one] at ew
  have nl : ¬(l:ℤ)∣1 := by exact_mod_cast hl.not_dvd_one
  exact ⟨bl,mt ew.dvd_iff.mp nl,mt eg.dvd_iff.mp gl⟩

#print axioms choose_b
#print axioms sample
end ThreeCubesResearch.CRHessian.Chart
