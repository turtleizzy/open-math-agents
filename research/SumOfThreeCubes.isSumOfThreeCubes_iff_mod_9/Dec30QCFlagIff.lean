import Dec30QCFlagLift

/-! After the elementary scaling reduction the two nonzero determinants suffice at every ordered noncube level. -/
namespace ThreeCubesResearch.QC

namespace Flag
open EisensteinResidual QuadraticAlgebra

open SumOfThreeCubes

def Reduced (n : ℤ) : Prop :=
  ¬∃ m : ℤ, n=27*m ∧ ¬(m ≡ 4 [ZMOD 9] ∨ m ≡ 5 [ZMOD 9])

def Found (n : ℤ) : Prop := ∃ (k : Key) (L e : ℤ), Test n k L e

theorem represents {n : ℤ} (h : Found n) : IsSumOfThreeCubes n := by
  obtain ⟨_,_,_,t⟩ := h
  obtain ⟨x,y,z,eq,_⟩ := t.recovers
  exact ⟨x,y,z,eq.symm⟩

theorem found_iff {n : ℤ} (hr : Reduced n) (hn : ¬∃ c : ℤ, c^3=n) :
    IsSumOfThreeCubes n ↔ Found n := by
  refine ⟨?_,represents⟩
  rintro ⟨x,y,z,eq⟩
  have usePair {a b c : ℤ} (he : a^3+b^3+c^3=n) (hu : ¬3 ∣ b+c) : Found n := by
    obtain ⟨d,L,h,_⟩ := lift hn he hu
    exact ⟨d,L,b+c,h⟩
  by_cases h : 3 ∣ y+z
  · by_cases j : 3 ∣ x+z
    · by_cases k : 3 ∣ x+y
      · obtain ⟨a,rfl⟩ : 3 ∣ x := by omega
        obtain ⟨b,rfl⟩ : 3 ∣ y := by omega
        obtain ⟨c,rfl⟩ : 3 ∣ z := by omega
        exact (hr ⟨a^3+b^3+c^3,by linear_combination eq,
          mod_9_of_isSumOfThreeCubes _ ⟨a,b,c,rfl⟩⟩).elim
      · exact usePair (a:=z) (by linear_combination -eq) k
    · exact usePair (a:=y) (by linear_combination -eq) j
  · exact usePair eq.symm h

private theorem descend
    (f : ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Reduced n →
      (¬∃ c : ℤ, c^3=n) → Found n)
    (n : ℤ) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    IsSumOfThreeCubes n := by
  by_cases hc : ∃ c : ℤ, c^3=n
  · obtain ⟨c,rfl⟩ := hc
    exact ⟨c,0,0,by simp⟩
  by_cases hr : Reduced n
  · exact represents (f n ha hr hc)
  have nz : n ≠ 0 := fun h => hc ⟨0,by rw [h]; decide⟩
  obtain ⟨m,hm,hm'⟩ := not_not.mp hr
  obtain ⟨x,y,z,eq⟩ := descend f m hm'
  exact ⟨3*x,3*y,3*z,by linear_combination hm+27*eq⟩
termination_by n.natAbs
decreasing_by omega

theorem flag_iff :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Reduced n →
      (¬∃ c : ℤ, c^3=n) → Found n := by
  exact ⟨fun f n ha hr hn => (found_iff hr hn).mp ((f n).mpr ha),
    fun f n => ⟨mod_9_of_isSumOfThreeCubes n,descend f n⟩⟩

#print axioms represents
#print axioms found_iff
#print axioms flag_iff

end Flag

end ThreeCubesResearch.QC
