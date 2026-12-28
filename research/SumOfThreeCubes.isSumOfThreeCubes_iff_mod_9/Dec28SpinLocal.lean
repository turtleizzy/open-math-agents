import Dec28SpinOdd
import Dec28SpinThree
import Dec28SpinTwo

/-! Every admissible level has a row whose determinant class divides two modulo the test modulus. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

variable {n a b : ℤ}

theorem clean_all (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (m : ℕ) (hm : 0 < m) :
    ∃ x y z : ℤ, Clean n (m:ℤ) x y z := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    exact ⟨0,0,0,by simp [Int.modEq_iff_dvd],by simpa using (isCoprime_one_left (x:=denominator 0 0 0) (R:=ℤ)),0,by simp [Int.modEq_iff_dvd]⟩
  | coprime x y hx hy cp ihx ihy =>
    obtain ⟨_,_,_,ha⟩ := ihx (by omega)
    obtain ⟨_,_,_,hb⟩ := ihy (by omega)
    rw [Nat.cast_mul]
    exact join_clean ha hb cp.isCoprime
  | prime_pow p k hp hk =>
    rw [Nat.cast_pow]
    by_cases h2 : p=2
    · subst p; exact clean_two n k
    by_cases h3 : p=3
    · subst p; exact clean_three hn k
    exact clean_odd hn hp h2 h3 hk

theorem init_row (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (m : ℕ) (hm : 0 < m) :
    ∃ a b x y z : ℤ, Row n (6*m) a x y z ∧ a*b ≡ 2 [ZMOD 6*m] := by
  obtain ⟨x,y,z,h⟩ := clean_all hn (6*m) (by omega)
  obtain ⟨a,b,r,e⟩ := h.produce
  exact ⟨a,b,x,y,z,by simpa using r,by simpa using e⟩

end ThreeCubesResearch.Spin
