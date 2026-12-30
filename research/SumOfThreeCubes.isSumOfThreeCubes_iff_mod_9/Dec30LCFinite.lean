import Dec30LCBonus

/-! The affine lower bound at a fixed scale using only the two homogeneous gap hypotheses and a size bound. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

open SCrit SCrit.Dyadic

variable {A₀ : Finset α} {base : α → ℕ} {E : Finset ℕ} {N Q : ℕ}

open SumOfThreeCubes

variable {P : Finset ℕ} {u : ℕ}

theorem finite_bound (row : Row n T) (no : ¬ IsSumOfThreeCubes n)
    (hm : 65536 ≤ m) (hw : 16 ≤ w) (few : E.card ≤ 2^(w^2)) (room : w^4 ≤ m^3)
    (stage : a = m*2^j)
    (parents : ∀ x ∈ A₀, Reg T (bits a E) E (8*a) (base x))
    (all : ∀ x ∈ A₀, ∀ p ∈ bonus a E, Reg T (bits a E) E (8*a) (base x*p))
    (cost : ∀ x ∈ A₀, 3*(modAt (base x) (bits a E):ℤ)^4+|n| ≤ 2^(2^(a^4):ℕ)) :
    (A₀ ×ˢ bonus a E).card * (bits a E).powerset.card ≤
      4*tally (A₀ ×ˢ bonus a E) (bits a E) (extra base) (away n T m) := by
  subst a
  have l : m ≤ m*2^j := Nat.le_mul_of_pos_right _ (by positivity)
  have b : E.card ≤ 2^((m*2^j)^3) := by
    apply few.trans
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)).trans
      (room.trans (Nat.pow_le_pow_left l _))
  have u := bonus_start row no (hm.trans l) b parents cost
  have c : ∀ y ∈ A₀ ×ˢ bonus (m*2^j) E,
      Reg T (bits (m*2^j) E) E (8*(m*2^j)) (extra base y) := by
    intro y i
    obtain ⟨s,t⟩ := mem_product.mp i
    exact all y.1 s y.2 t
  have s := all_scales (j:=j) hm few room le_rfl (Subset.refl (bits (m*2^j) E))
  have v := Fits.descend row (primes_cube _ _) c hm hw few room s u
  exact Fits.quarter row v c hm hw few room

#print axioms finite_bound

end
end ThreeCubesResearch.LC
