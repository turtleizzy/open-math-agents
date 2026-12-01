import Conjecture14
import FormalConjecturesForMathlib.NumberTheory.PolygonalNumber

namespace SomuTran

/-- The convention on p. 3 of Somu and Tran, including index zero. -/
private theorem polygonal_eq_paper {s : ℕ} (hs : 4 ≤ s) (k : ℕ) :
    polygonal s k = Nat.polygonalNumber s k := by
  cases k with
  | zero => simp [polygonal]
  | succ k =>
    have hA : (s-2)*(k+1)-(s-4)=(s-2)*k+2 := by rw [Nat.mul_succ]; omega
    unfold polygonal Nat.polygonalNumber
    rw [hA,Nat.add_one_sub_one,
      show (k+1)*((s-2)*k+2)=(s-2)*(k+1)*k+(k+1)*2 by ring,
      Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

/-- Conjecture 14 as written on p. 11, expanding the definition of a practical number
to finite sets of distinct positive divisors and using the paper's polygonal formula. -/
theorem conjecture14_source_statement (s : ℕ)
    (hs : s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 10)
    (n : ℕ) (hn : 0 < n) :
    ∃ p i j : ℕ, 0 < p ∧
      (∀ t : ℕ, 0 < t → t ≤ p → ∃ D : Finset ℕ,
        (∀ d ∈ D, 0 < d ∧ d ∣ p) ∧ t = ∑ d ∈ D, d) ∧
      n = p + ((s-2)*i*(i-1)/2+i) + ((s-2)*j*(j-1)/2+j) := by
  have hs' : s ∈ ({4,5,6,7,8,10} : Finset ℕ) := by simpa using hs
  have hs4 : 4 ≤ s := by omega
  obtain ⟨p,i,j,hp,ht,he⟩ := conjecture14 s hs' hn
  refine ⟨p,i,j,hp,?_,?_⟩
  · intro t _ hle
    obtain ⟨D,hD,heq⟩ := ht t hle
    refine ⟨D,fun d hd => ?_,heq⟩
    have h := Nat.mem_divisors.mp (hD hd)
    exact ⟨Nat.pos_of_dvd_of_pos h.1 hp,h.1⟩
  · simpa only [polygonal_eq_paper hs4,Nat.polygonalNumber] using he

end SomuTran

#print axioms SomuTran.conjecture14_source_statement
