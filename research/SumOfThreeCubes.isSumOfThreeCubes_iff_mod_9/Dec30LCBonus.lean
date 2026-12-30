import Dec30LCAway

/-! Concrete dyadic ranges for the independent prime and the common Boolean cube. -/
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

def bits (a : ℕ) (E : Finset ℕ) := cubeSet (8*a) E
def bonus (a : ℕ) (E : Finset ℕ) := strip (2^(2*(1024*a^4))) \ E

theorem bonus_spec (i : p ∈ bonus a E) :
    p.Prime ∧ p ≤ 2^(2*(1024*a^4)+1) ∧ p ∉ E := by
  obtain ⟨l,r⟩ := mem_sdiff.mp i
  obtain ⟨j,_,h⟩ := mem_strip.mp l
  rw [pow_succ']
  exact ⟨j,h,r⟩

theorem bonus_many (g : 65536 ≤ a) (few : E.card ≤ 2^(a^3)) :
    2^rate a*2^(a^4) ≤ (bonus a E).card := by
  obtain ⟨l,r,t,s⟩ := monomial g
  have e : E.card ≤ 2^(1024*a^4) := few.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have v := (rate_size g).2.2
  rw [←pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (enough_strip (by omega) e)

theorem bonus_start (row : Row n T) (no : ¬ IsSumOfThreeCubes n)
    (g : 65536 ≤ a) (few : E.card ≤ 2^(a^3))
    (all : ∀ x ∈ A₀, Reg T (bits a E) E (8*a) (base x))
    (cost : ∀ x ∈ A₀, 3*(modAt (base x) (bits a E):ℤ)^4+|n| ≤ 2^(2^(a^4):ℕ)) :
    Fits n T (A₀ ×ˢ bonus a E) (bits a E) (extra base) a := by
  have w := Nat.pow_le_pow_left (show 8*a+1 ≤ 9*a by omega) 4
  rw [mul_pow] at w
  have t : 1 ≤ a^4 := one_le_pow₀ (by omega)
  exact Fits.start (k := 8192*a^4) row no (fun _ i => (bonus_spec i).1)
    (fun _ i => (bonus_spec i).2.1) (by rw [height_eq]; omega)
    (by omega) all cost (bonus_many g few)

#print axioms bonus_many
#print axioms bonus_start

end
end ThreeCubesResearch.LC
