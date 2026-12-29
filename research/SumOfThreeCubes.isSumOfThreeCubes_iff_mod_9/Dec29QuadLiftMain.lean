import Dec29QuadLiftFourth
import Dec29BlockCriterion

/-! A double-precision path at height O(q^(5/4)) for the explicit prime-block moduli. -/
namespace ThreeCubesResearch.QuadLift

open Stride (Vec cube)
open Block

theorem five_fourths {n : ℤ} (ok : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    ∃ (C : ℤ) (S : ℕ → Vec), 0< C ∧ Coherent S ∧
      (∀ j : ℕ, (modulus j:ℤ)^2∣cube (S j)-n) ∧
      ∀ j i, |S j i|^4 ≤ C^4*(modulus j:ℤ)^5 := by
  by_cases z : n=0
  · subst n
    exact ⟨1,fun _ => 0, by decide,fun _ _ => by simp,fun _ => by simp [cube],
      fun j i => by simp⟩
  obtain ⟨D,A,C,T,h,_,u⟩ := universal z ok 1 Nat.one_pos
  refine ⟨C,fun j => T (modulus j),u.pos,?_,fun j => u.accurate _ (modulus_pos j),?_⟩
  · intro j i
    exact u.compatible _ _ (modulus_pos j) (modulus_pos (j+1))
      (by rw [Block.next];exact dvd_mul_right _ _) i
  · intro j i
    exact u.four (by push_cast;exact h.two.pow_right) (by positivity : 0<2^j)
      (piece_pos j) (piece_upper j) i

#print axioms universal
#print axioms five_fourths

end ThreeCubesResearch.QuadLift
