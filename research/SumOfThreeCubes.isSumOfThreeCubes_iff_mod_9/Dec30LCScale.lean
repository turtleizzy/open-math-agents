import Dec30LCStep

/-! Explicit dyadic exponents absorb the two counting losses at every step. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

def width (m : ℕ) := 256*m^2
def height (m : ℕ) := width m * width m
def pool (m : ℕ) := 128*m^2
def tax (m : ℕ) := m^2-8000*m
def rate (m : ℕ) := 256*m^4-3200000*m^3
def budget (m : ℕ) := 1000000*m^3

theorem height_eq (m : ℕ) : height m = 65536*m^4 := by
  unfold height width
  ring

theorem gain_add (m : ℕ) :
    height m + width m*(15*width m) = height (2*m) := by
  unfold height width
  ring

theorem back_ok (m : ℕ) : (width m+1)*(width m-1) ≤ height m := by
  unfold height
  cases width m with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one]
    nlinarith

theorem monomial (g : 65536 ≤ m) :
    1 ≤ m^2 ∧ 65536*m ≤ m^2 ∧ 65536*m^2 ≤ m^3 ∧ 65536*m^3 ≤ m^4 := by
  refine ⟨one_le_pow₀ (by omega),?_,?_,?_⟩
  · rw [sq];exact Nat.mul_le_mul_right _ g
  · rw [show m^3=m*m^2 by ring];exact Nat.mul_le_mul_right _ g
  rw [show m^4=m*m^3 by ring];exact Nat.mul_le_mul_right _ g

theorem rate_size (g : 65536 ≤ m) :
    1 ≤ rate m ∧ rate m + 2 ≤ height m ∧ rate m ≤ 256*m^4 := by
  obtain ⟨a,b,c,d⟩ := monomial g
  rw [height_eq]
  unfold rate
  omega

theorem price_up (g : 65536 ≤ m) :
    rate m + 2 + (tax m+1)*(15*width m) ≤ rate (2*m) := by
  obtain ⟨a,b,c,d⟩ := monomial g
  unfold tax rate width
  rw [add_mul,tsub_mul,one_mul]
  ring_nf
  omega

theorem price_down (g : 65536 ≤ m) :
    rate m + 2 + budget m ≤ (tax m-4)*(width m-1) := by
  obtain ⟨a,b,c,d⟩ := monomial g
  unfold tax rate width budget
  rw [mul_tsub,mul_one,tsub_mul,tsub_mul]
  ring_nf
  omega

#print axioms price_up
#print axioms price_down

end
end ThreeCubesResearch.LC
