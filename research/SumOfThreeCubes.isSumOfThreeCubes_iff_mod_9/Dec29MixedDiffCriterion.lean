import Dec29MixedDiffOperator
import Dec29MixedDiffRow

/-! A finite polynomial bound sufficient for an infinite balanced ternary sequence with fixed surplus. -/
namespace ThreeCubesResearch.MixedDiff

open XS.Tri

theorem criterion (n : ℤ) (j : ℕ) (L : List ℕ)
    (hj : 2 ≤ j) (hl : 0 ∉ L) (start : 28 ≤ depth L)
    (span : depth L+1 ≤ j*2)
    (small : (mass L+1)*(108*3^j*((L.sum:ℤ)+1)) ≤ 3^depth L) :
    (¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
      Strong n (j*3+(depth L+1)) (j*3+1) := by
  constructor
  · intro ha
    by_cases hc : n%9=3 ∨ n%9=6
    · exact row hc hj hl (control L) span small
    unfold Int.ModEq at ha
    exact (five_start (n:=n) (j*3) (by omega)).weaken (by omega) le_rfl
  rintro ⟨x,y,z,h⟩
  apply admissible_of_level (x:=x.val (j*3+(depth L+1))) (y:=y.val (j*3+(depth L+1)))
    (z:=z.val (j*3+(depth L+1)))
  exact (pow_dvd_pow (3:ℤ) (show 2 ≤ j*3+(depth L+1)+(j*3+1) by omega)).trans
    (h _ le_rfl)

#print axioms criterion

end ThreeCubesResearch.MixedDiff
