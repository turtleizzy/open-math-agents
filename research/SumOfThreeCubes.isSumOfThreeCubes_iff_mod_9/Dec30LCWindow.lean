import Dec30LCCorner

/-! The window is large enough to support a dyadic chain with all the required primes. -/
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

open RootBarrier
variable {c d r₀ : ℕ}

set_option exponentiation.threshold 1400100

/-- The scale a is rounded up from a fourth root of a logarithm. -/
structure Scale (a b : ℕ) : Prop where
  big : 65536 ≤ a
  left : b^1024 ≤ 2^(a^4)
  right : 2^(a^4) ≤ b^16384

theorem scale_exists (g : 65536 ≤ m) (l : 2^(m^4) < b) :
    ∃ j, Scale (m*2^j) b := by
  have y : ∃ j : ℕ, b^1024 ≤ 2^((m*2^j)^4) := by
    let j := b^1024
    have t : j ≤ m*2^j := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by omega))
    have w : 1 ≤ m*2^j := Nat.mul_pos (by omega) (by positivity)
    exact ⟨j,(t.trans (le_self_pow₀ w (by decide))).trans Nat.lt_two_pow_self.le⟩
  let j := Nat.find y
  have v : b^1024 ≤ 2^((m*2^j)^4) := Nat.find_spec y
  have h : j ≠ 0 := by
    intro e
    simp only [e,pow_zero,mul_one] at v
    exact (not_le_of_gt l) ((le_self_pow₀ (by omega : 1 ≤ b) (by decide)).trans v)
  have t : 2^((m*2^(j-1))^4) ≤ b^1024 :=
    (lt_of_not_ge (Nat.find_min y (show j-1 < j by omega))).le
  have r := Nat.pow_le_pow_left t 16
  rw [←pow_mul,←pow_mul,show (1024:ℕ)*16=16384 by rfl] at r
  have e : m*2^j = m*2^(j-1)*2 := by
    conv => lhs;rw [←Nat.sub_add_cancel (show 1 ≤ j by omega),pow_succ,←mul_assoc]
  refine ⟨j,g.trans (Nat.le_mul_of_pos_right _ (by positivity)),v,?_⟩
  rw [e,mul_pow]
  exact r

def powerCost (a : ℕ) := (8*a)^2+8*a

theorem Scale.allowance (g : Scale a b) :
    16 ≤ powerCost a ∧ 2^(3*powerCost a) ≤ b ∧ 2*(1024*a^4)+1 ≤ b := by
  have y := g.big
  have c : 16 ≤ powerCost a := by unfold powerCost; omega
  have r : powerCost a ≤ 72*a^2 := by unfold powerCost; nlinarith
  have t : 4000000 ≤ a^2 := by nlinarith
  have w : 3*powerCost a*16384 ≤ a^4 := by nlinarith only [r,Nat.mul_le_mul_right (a^2) t]
  have v : 2^(3*powerCost a) ≤ b := by
    apply le_of_pow_le_pow_left₀ (by decide : (16384:ℕ) ≠ 0) (Nat.zero_le _)
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) w).trans g.right
  refine ⟨c,v,?_⟩
  have k : 64*a^2 ≤ powerCost a := by unfold powerCost; nlinarith
  have p := Nat.pow_le_pow_left k 2
  apply le_trans _ ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show powerCost a ≤ 3*powerCost a by omega)).trans v)
  nlinarith only [p,SCrit.Dyadic.room c,Nat.zero_le (powerCost a),Nat.zero_le (a^4)]

#print axioms scale_exists
#print axioms Scale.allowance

end
end ThreeCubesResearch.LC
