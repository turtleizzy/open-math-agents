import Dec30QCSftNine

/-! One irreducible binary cubic represents a fixed target at every finite modulus. -/
namespace ThreeCubesResearch.QC

namespace Sft

open CubicPath PrimeDenominatorForms CubicValueCRT

variable {n b k m t s : ℤ} {p : ℕ}

def Pattern (n : ℤ) : Prop :=
  (n%9=1 ∨ n%9=2) ∨ n%9=3 ∨ n%27=18 ∨ 27 ∣ n

def Admits (k n : ℤ) : Prop := ∀ M : ℕ, M ≠ 0 → Represents (C k) n M

theorem choose_sign (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    Pattern n ∨ Pattern (-n) := by
  unfold Pattern
  unfold Int.ModEq at hn
  omega

theorem by_sign (h : Admits k (-n)) : Admits k n := by
  intro M hM
  obtain ⟨t,s,r,e⟩ := h M hM
  refine ⟨-t,-s,-r,?_⟩
  rw [val] at e ⊢
  unfold G at *
  linear_combination -e

theorem Rule.all (c : Rule n b k) (hn : Pattern n) : Admits k n := by
  intro M hm
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨0,0,one_dvd _⟩
  | prime_pow p e hp _ =>
    by_cases h : p=3
    · subst p
      rcases hn with hn|hn|hn|hn
      · exact c.unit3 hn e
      · exact c.single hn e
      · exact c.double hn e
      · exact c.triple hn e
    exact c.away hp h e
  | coprime a b ha hb hab ihA ihB =>
    exact combine hab (ihA (by omega)) (ihB (by omega))

theorem family (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (L : ℕ) :
    ∃ k : ℤ, (L:ℤ)< |k| ∧
      Irreducible (polynomial 1 (3*(k^2-2*k-1)) (3*(3*k+1)) (-1)) ∧ Admits k n := by
  by_cases h : n=0
  · subst n
    refine ⟨L+2,?_,irred ?_,?_⟩
    · rw [lt_abs]; omega
    · rw [lt_abs]; omega
    · intro M _
      refine ⟨0,0,?_⟩
      rw [val,axis]
      simp
  rcases choose_sign hn with p|p
  · obtain ⟨b,k,c,t⟩ := unbounded h (L+1)
    exact ⟨k,by omega,irred (by omega),c.all p⟩
  obtain ⟨b,k,c,t⟩ := unbounded (neg_ne_zero.mpr h) (L+1)
  exact ⟨k,by omega,irred (by omega),by_sign (c.all p)⟩

#print axioms Rule.all
#print axioms family

end Sft

end ThreeCubesResearch.QC
