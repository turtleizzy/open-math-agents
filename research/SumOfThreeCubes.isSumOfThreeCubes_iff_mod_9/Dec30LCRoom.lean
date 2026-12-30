import Dec30LCScale

/-! Enough prime positions for the upward and downward choices. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

def eighth (m : ℕ) := 2^(pool m-3)
def gate (m : ℕ) := 2^(pool m-tax m)
def credit (m : ℕ) := 2^(tax m+1)
def debit (m : ℕ) := 2^(tax m-4)

theorem counts (g : 65536 ≤ m) :
    2^pool m = 8*eighth m ∧
    2^pool m = 2^tax m*gate m ∧
    2*debit m*gate m = eighth m := by
  obtain ⟨a,b,c,d⟩ := monomial g
  unfold eighth gate debit pool tax
  rw [show (8:ℕ) = 2^3 by decide,← pow_add,←pow_add]
  constructor
  · congr 1
    omega
  constructor
  · congr 1
    omega
  rw [show 2*2^(m^2-8000*m-4) = 2^(m^2-8000*m-4+1) by exact (pow_succ' (2:ℕ) _).symm,
    ←pow_add]
  congr 1
  omega

theorem large_enough (g : 65536 ≤ m) :
    height m ≤ eighth m ∧ height m ≤ gate m ∧ 30*width m ≤ height m := by
  obtain ⟨a,b,c,d⟩ := monomial g
  have l : width m ≤ 2^(8+m^2) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left (2^8) Nat.lt_two_pow_self.le
  have v : height m ≤ 2^(8+m^2+(8+m^2)) := by
    rw [pow_add]
    exact Nat.mul_le_mul l l
  refine ⟨v.trans (Nat.pow_le_pow_right (by decide) ?_),
    v.trans (Nat.pow_le_pow_right (by decide) ?_),?_⟩
  · unfold pool;omega
  · unfold pool tax;omega
  unfold height
  exact Nat.mul_le_mul_right _ (by unfold width;omega)

theorem budget_clip (g : 65536 ≤ m) : (debit m*8)^(width m-1) ≤ 2^height m := by
  obtain ⟨a,b,c,d⟩ := monomial g
  unfold debit height
  rw [show (8:ℕ)=2^3 by decide,←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by unfold width tax;omega)
    (Nat.sub_le _ _))

#print axioms counts
#print axioms large_enough
#print axioms budget_clip

end
end ThreeCubesResearch.LC
