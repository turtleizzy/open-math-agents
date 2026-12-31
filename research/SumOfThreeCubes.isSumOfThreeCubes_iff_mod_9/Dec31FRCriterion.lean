import Dec31FRStar
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! A finite test equivalent to representation by three signed cubes.
The outstanding assertion is the existence of the patches on admissible levels. -/
namespace ThreeCubesResearch.FR

open SumOfThreeCubes
set_option maxHeartbeats 900000

set_option exponentiation.threshold 5000 in
theorem frame {s : ℕ} (b : 5000 ≤ s) : Frame (s^2) := by
  have p : 0 < s := by omega
  have l : s ≤ s^2 := le_self_pow₀ p (by decide)
  refine ⟨by omega,?_⟩
  have u : s^2+1 ≤ (s^2)^2 := by
    have h : 2 ≤ s^2 := by omega
    nlinarith only [h]
  calc
    _ ≤ (s^2)^2 * (s^2)^2000 := Nat.mul_le_mul_right _ u
    _ = s^4004 := by rw [← pow_add,← pow_mul]
    _ < (2^s)^4004 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
    _ ≤ 2^(s^2) := by
      rw [← pow_mul,sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

def Supply (n : ℤ) := ∃ H M Q, Scale n H M Q ∧ Star n H M Q

theorem criterion (n : ℤ) : IsSumOfThreeCubes n ↔ Supply n := by
  constructor
  · rintro ⟨a,b,c,e⟩
    obtain ⟨H,h,t⟩ := constant (n:=n) ⟨a,b,c,e.symm⟩
    let s := (100*(|n|+1)*(H+1)).natAbs + 5000
    have j : 5000 ≤ s := by unfold s;omega
    have p : 0 < s := by omega
    refine ⟨H,s^2,(s^2)^16,⟨frame j,h,?_,le_rfl,?_⟩,t _ _ (by positivity)⟩
    · have l : s ≤ s^2 := le_self_pow₀ p (by decide)
      unfold s at *
      omega
    exact Nat.le_mul_of_pos_left _ (by decide)
  rintro ⟨H,M,Q,g,f⟩
  obtain ⟨a,b,c,e⟩ := f.recover g
  exact ⟨a,b,c,e.symm⟩

theorem reduction :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    (∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Supply n) := by
  constructor
  · exact fun h n r => (criterion n).mp ((h n).mpr r)
  exact fun h n => ⟨mod_9_of_isSumOfThreeCubes n, fun r => (criterion n).mpr (h n r)⟩

#print axioms frame
#print axioms criterion
#print axioms reduction

end ThreeCubesResearch.FR
