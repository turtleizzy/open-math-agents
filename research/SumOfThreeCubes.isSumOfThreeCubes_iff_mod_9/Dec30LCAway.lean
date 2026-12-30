import Dec30LCDifference
import Dec30SCritBand

/-! A positive fraction of moduli stay away from zero in both counting problems. -/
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

theorem combined (n : ℤ) (T : ℕ → Vec) (A₀ : Finset α) (base : α → ℕ)
    (m : ℕ) (S : Finset ℕ) :
    A₀.card*S.powerset.card ≤ tally A₀ S base (away n T m) +
      tally A₀ S base (flags n T m) + tally A₀ S base (closeFlag n T m) := by
  have e : A₀.card*S.powerset.card = ∑ _x ∈ A₀, ∑ _I ∈ S.powerset, (1:ℕ) := by simp
  rw [e]
  unfold tally total
  simp only [← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun I _ => ?_
  unfold flags away closeFlag
  split_ifs <;> first | decide | tauto

theorem Fits.quarter (row : Row n T) (v : Fits n T A₀ S base m)
    (all : ∀ x ∈ A₀, Reg T S E N (base x))
    (hm : 65536 ≤ m) (hw : 16 ≤ w) (few : E.card ≤ 2^(w^2)) (room : w^4 ≤ m^3) :
    A₀.card*S.powerset.card ≤ 4*tally A₀ S base (away n T m) := by
  have c : 4*tally A₀ S base (closeFlag n T m) ≤ A₀.card*S.powerset.card := by
    have e : A₀.card*S.powerset.card = ∑ _x ∈ A₀, S.powerset.card := by simp
    unfold tally
    rw [e,mul_sum]
    exact sum_le_sum fun x h => Reg.close_count row (all x h) hm hw few room
  have d := Fits.half hm v
  have l := combined n T A₀ base m S
  omega

theorem all_scales (hm : 65536 ≤ m) (few : E.card ≤ 2^(w^2))
    (room : w^4 ≤ m^3) (t : 8*(m*2^j) ≤ N) (s : cubeSet N E ⊆ S) :
    ∀ i < j, Supply S (m*2^i) := by
  intro i hi
  have a : m ≤ m*2^i := Nat.le_mul_of_pos_right _ (by positivity)
  have b : 16*(m*2^i) ≤ N := by
    have l := Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi)
    rw [pow_succ,←mul_assoc] at l
    omega
  have v : w ≤ m := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Nat.zero_le m)
    exact room.trans (Nat.pow_le_pow_right (by omega) (by decide))
  exact lc_supply (hm.trans a) b (few.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left (v.trans a) _))) s

#print axioms Fits.quarter
#print axioms all_scales

end
end ThreeCubesResearch.LC
