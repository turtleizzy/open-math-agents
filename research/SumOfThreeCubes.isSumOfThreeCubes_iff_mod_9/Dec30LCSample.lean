import Dec30LCPool

/-! One reverse induction step for arbitrary mixtures of uniformly sampled cubes. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

variable {A₀ : Finset α} {base : α → ℕ}

def tally (A₀ : Finset α) (S : Finset ℕ) (base : α → ℕ) (f : ℕ → ℕ) :=
  ∑ x ∈ A₀, total S (base x) f

def Fits (n : ℤ) (T : ℕ → Vec) (A₀ : Finset α) (S : Finset ℕ)
    (base : α → ℕ) (m : ℕ) :=
  2^rate m * tally A₀ S base (flags n T m) ≤ A₀.card*S.powerset.card

def Light (n : ℤ) (T : ℕ → Vec) (A₀ : Finset α) (S : Finset ℕ)
    (base : α → ℕ) (m : ℕ) :=
  tally A₀ S base (clipped n T m) ≤ 2^budget m * (A₀.card*S.powerset.card)

theorem sample_count (row : Row n T) (bp : ∀ x ∈ A₀, 0 < base x) (pr : primes S)
    (s : Supply S m) (p : 65536 ≤ m) :
    weight m * tally A₀ S base (flags n T m) ≤
      2^budget m * (A₀.card*S.powerset.card) +
      2^budget m * (2^rate (2*m) * tally A₀ S base (flags n T (2*m))) +
      tally A₀ S base (clipped n T m) := by
  have e : A₀.card*S.powerset.card = ∑ _x ∈ A₀, S.powerset.card := by simp
  rw [e]
  unfold tally
  simp only [mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x h => global_count row (bp x h) pr s p

theorem Fits.reduce (row : Row n T) (bp : ∀ x ∈ A₀, 0 < base x) (pr : primes S)
    (s : Supply S m) (p : 65536 ≤ m)
    (u : Light n T A₀ S base m) (v : Fits n T A₀ S base (2*m)) :
    Fits n T A₀ S base m := by
  have e := sample_count row bp pr s p
  unfold Fits at v ⊢
  unfold Light at u
  have y := Nat.mul_le_mul_left (2^budget m) v
  have l := e.trans (Nat.add_le_add (Nat.add_le_add le_rfl y) u)
  rw [weight,pow_add,pow_add] at l
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^budget m)
  nlinarith only [l,Nat.zero_le (2^budget m * (A₀.card*S.powerset.card))]

#print axioms Fits.reduce

end
end ThreeCubesResearch.LC
