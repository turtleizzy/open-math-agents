import Dec30LCApply

/-! A linear inequality on one cube of prime multipliers. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

def weight (m : ℕ) := 2^(rate m+2+budget m)

theorem pay_sparse (g : 65536 ≤ m) (h : 2^eighth m * i ≤ j) :
    weight m * i ≤ 2^budget m * j := by
  have v := (rate_size g).2.1.trans (large_enough g).1
  have e := (Nat.mul_le_mul_right i (Nat.pow_le_pow_right (by decide : 0 < 2) v)).trans h
  rw [weight,add_comm (rate m+2),pow_add,mul_assoc]
  exact Nat.mul_le_mul_left _ e

theorem pay_increase (g : 65536 ≤ m) (h : i ≤ j*credit m^(15*width m)) :
    weight m * i ≤ 2^budget m * (2^rate (2*m) * j) := by
  apply (Nat.mul_le_mul_left _ h).trans
  rw [weight,add_comm (rate m+2),pow_add,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [mul_comm j,←mul_assoc,credit,←pow_mul,←pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (price_up g))

theorem pay_decrease (g : 65536 ≤ m) (h : debit m^(width m-1)*i ≤ j) :
    weight m * i ≤ j := by
  rw [debit,←pow_mul] at h
  exact (Nat.mul_le_mul_right i
    (Nat.pow_le_pow_right (by decide : 0 < 2) (price_down g))).trans h

theorem local_count (row : Row n T) (bp : 0 < b) (g : Band S (width m))
    (d : S.card = 2^pool m) (p : 65536 ≤ m) :
    weight m * (activeTests n T b (height m) S).card ≤
      2^budget m * S.powerset.card +
      2^budget m * (2^rate (2*m) * (activeTests n T b (height (2*m)) S).card) +
      ∑ I ∈ S.powerset, clipped n T m (modAt b I) := by
  obtain ⟨u,v,z,l,e,a,y⟩ := scale_step row bp g d p
  rw [l,mul_add,mul_add]
  exact Nat.add_le_add (Nat.add_le_add (pay_sparse p e) (pay_increase p a)) (pay_decrease p y)

#print axioms local_count

end
end ThreeCubesResearch.LC
