import Dec30LCSeed

/-! The uniform top rate for a mixture of cubes with an independent extra prime. -/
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

def extra (base : α → ℕ) (y : α × ℕ) := base y.1*y.2

theorem modAt_extra (b p : ℕ) (I : Finset ℕ) :
    modAt (b*p) I = modAt b I * p := by unfold modAt; ring

theorem Fits.start (row : Row n T) (no : ¬ IsSumOfThreeCubes n)
    (pr : primes P) (small : ∀ p ∈ P, p ≤ 2^u)
    (size : k+u ≤ height m) (big : 6+3*(N+1)^4 ≤ 4*k)
    (all : ∀ x ∈ A₀, Reg T S E N (base x))
    (cost : ∀ x ∈ A₀, 3*(modAt (base x) S:ℤ)^4+|n| ≤ 2^L)
    (many : 2^rate m*L ≤ P.card) :
    Fits n T (A₀ ×ˢ P) S (extra base) m := by
  unfold Fits tally
  rw [sum_product,card_product,mul_assoc]
  have r : A₀.card*(P.card*S.powerset.card) = ∑ _x ∈ A₀, P.card*S.powerset.card := by simp
  rw [r,mul_sum]
  apply sum_le_sum
  intro x hx
  have a := all x hx
  unfold Reg at a
  have pos : 0 < base x := by exact_mod_cast a.pos
  have pos' := modAt.pos pos (show primes S from a.primes)
  have v : P.card*S.powerset.card = ∑ _I ∈ S.powerset, P.card := by simp [mul_comm]
  unfold total
  rw [sum_comm,v,mul_sum]
  apply sum_le_sum
  intro I i
  have h := mem_powerset.mp i
  have z := modAt.dvd (base x) h
  have e : (modAt (base x) I:ℤ) ≤ (modAt (base x) S:ℤ) := by
    exact_mod_cast Nat.le_of_dvd pos' z
  have len : 3*(modAt (base x) I:ℤ)^4+|n| ≤ 2^L := by
    apply le_trans _ (cost x hx)
    gcongr
  simp only [extra,modAt_extra]
  exact (Nat.mul_le_mul_left _ (seed_count row no (Nat.pos_of_dvd_of_pos z pos')
    pr small size (Reg.apart row (all x hx) h big) len)).trans many

#print axioms Fits.start

end
end ThreeCubesResearch.LC
