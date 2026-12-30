import Dec30LCIterate
import Dec30SCritMoment

/-! Clipped first moments for arbitrary mixtures with the same excluded primes. -/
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

def Reg (T : ℕ → Vec) (S E : Finset ℕ) (N b : ℕ) :=
  Setup (axis T (modAt b S)) (b:ℤ) S E N

theorem Light.from_setup (row : Row n T)
    (all : ∀ x ∈ A₀, Reg T S E N (base x))
    (hm : 65536 ≤ m) (hw : 16 ≤ w) (few : E.card ≤ 2^(w^2)) (room : w^4 ≤ m^3) :
    Light n T A₀ S base m := by
  unfold Light tally
  have e : A₀.card*S.powerset.card = ∑ _x ∈ A₀, S.powerset.card := by simp
  rw [e,mul_sum]
  exact sum_le_sum fun x s => SCrit.Dyadic.load_sum row (all x s) hm hw few room

theorem Fits.descend (row : Row n T) (pr : primes S)
    (all : ∀ x ∈ A₀, Reg T S E N (base x))
    (hm : 65536 ≤ m) (hw : 16 ≤ w) (few : E.card ≤ 2^(w^2)) (room : w^4 ≤ m^3)
    (s : ∀ i < j, Supply S (m*2^i)) (v : Fits n T A₀ S base (m*2^j)) :
    Fits n T A₀ S base m := by
  have p : ∀ x ∈ A₀, 0 < base x := by
    intro x hx
    have a : Setup _ _ _ _ _ := all x hx
    exact_mod_cast a.pos
  refine Fits.iterate row p pr hm s ?_ v
  intro i hi
  have k : m ≤ m*2^i := Nat.le_mul_of_pos_right _ (by positivity)
  exact Light.from_setup row all (hm.trans k) hw few (room.trans (Nat.pow_le_pow_left k _))

#print axioms Light.from_setup
#print axioms Fits.descend

end
end ThreeCubesResearch.LC
