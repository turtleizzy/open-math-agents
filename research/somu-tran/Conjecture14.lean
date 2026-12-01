import TwoSquares
import Theorem
import Hexagonal
import Heptagonal
import Octagonal
import Decagonal

namespace SomuTran

/-- The ordinary `s`-gonal number, with index zero permitted. -/
def polygonal (s k : ℕ) := k*((s-2)*k-(s-4))/2

private lemma even_polygonal (a k : ℕ) (ha : 1 ≤ a) :
    polygonal (2*a+2) k = k*(a*k-(a-1)) := by
  unfold polygonal
  have h1 : 2*a+2-2=2*a := by omega
  have h2 : 2*a+2-4=2*(a-1) := by omega
  rw [h1,h2,mul_assoc,←Nat.mul_sub,←mul_assoc,mul_comm k 2,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]

/-- Somu and Tran's Conjecture 14, under the positive practical-number convention. -/
theorem conjecture14 (s : ℕ) (hs : s ∈ ({4,5,6,7,8,10} : Finset ℕ))
    {n : ℕ} (hn : 0<n) :
    ∃ p i j : ℕ, 0<p ∧ Nat.IsPractical p ∧ n=p+polygonal s i+polygonal s j := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · have h (k : ℕ) : polygonal 4 k=k^2 := by simpa [pow_two] using even_polygonal 1 k (by decide)
    simpa only [h] using A373686.practical_plus_two_squares hn
  · exact A373687.every_positive_is_practical_plus_two_pentagonal hn
  · have h (k : ℕ) : polygonal 6 k=A373688.hexagonal k := even_polygonal 2 k (by decide)
    simpa only [h] using A373688.all_positive n hn
  · exact PracticalHeptagonal.all_positive n hn
  · have h (k : ℕ) : polygonal 8 k=A374415.octagonal k := even_polygonal 3 k (by decide)
    simpa only [h] using A374415.all_positive n hn
  · have h (k : ℕ) : polygonal 10 k=A375582.decagonal k := even_polygonal 4 k (by decide)
    simpa only [h] using A375582.all_positive n hn

end SomuTran

#print axioms SomuTran.conjecture14
