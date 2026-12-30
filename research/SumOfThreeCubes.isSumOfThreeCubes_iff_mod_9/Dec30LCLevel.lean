import Dec30LCMask

/-! Integer height scales for adding and removing primes from a dyadic interval. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

def Tiny (h q : ℕ) (X : Vec) := (2:ℤ)^(4*h)*sz X^3 ≤ (q:ℤ)^4

def Good (n : ℤ) (T : ℕ → Vec) (h q : ℕ) := ∃ X, Hit n T q X ∧ Tiny h q X

structure Band (S : Finset ℕ) (s : ℕ) : Prop where
  pr : primes S
  low : ∀ p ∈ S, 2^s ≤ p
  high : ∀ p ∈ S, p ≤ 2^(s+1)

theorem Tiny.up (x : Tiny h q X) (le : 2^k*q ≤ w) : Tiny (h+k) w X := by
  have g : ((2:ℤ)^k*q)^4 ≤ (w:ℤ)^4 := by exact_mod_cast Nat.pow_le_pow_left le 4
  unfold Tiny at x ⊢
  rw [mul_add (4:ℕ),pow_add,mul_comm (4:ℕ) k,pow_mul (2:ℤ) k 4,mul_comm ((2:ℤ)^(4*h)),mul_assoc]
  rw [mul_pow] at g
  exact (mul_le_mul_of_nonneg_left x (by positivity)).trans g

theorem Tiny.down (x : Tiny h q X) (le : q ≤ 2^h*w) : Tiny 0 w X := by
  have g : (q:ℤ)^4 ≤ ((2:ℤ)^h*w)^4 := by exact_mod_cast Nat.pow_le_pow_left le 4
  unfold Tiny at x ⊢
  rw [mul_comm (4:ℕ) h,pow_mul] at x
  rw [mul_pow] at g
  rw [mul_zero,pow_zero,one_mul]
  exact le_of_mul_le_mul_left (x.trans g) (by positivity)

theorem Band.prod_lower (g : Band S s) (i : I ⊆ S) :
    2^(s*I.card) ≤ ∏ p ∈ I, p := by
  rw [pow_mul,←prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p u => g.low p (i u)

theorem Band.prod_upper (g : Band S s) (i : I ⊆ S) :
    (∏ p ∈ I, p) ≤ 2^((s+1)*I.card) := by
  rw [pow_mul,←prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p u => g.high p (i u)

#print axioms Tiny.up
#print axioms Tiny.down

end
end ThreeCubesResearch.LC
