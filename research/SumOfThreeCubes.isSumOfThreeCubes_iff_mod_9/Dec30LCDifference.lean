import Dec30LCExtra

/-! Uniformly small differences are also rare, by the homogeneous tail estimate. -/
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

def Close (n : ℤ) (T : ℕ → Vec) (h q : ℕ) :=
  ∃ X Y, Hit n T q X ∧ Hit n T q Y ∧ X ≠ Y ∧ Tiny h q (X-Y)

def closeFlag (n : ℤ) (T : ℕ → Vec) (m q : ℕ) : ℕ :=
  if Close n T (height m) q then 1 else 0

def away (n : ℤ) (T : ℕ → Vec) (m q : ℕ) : ℕ :=
  if Good n T (height m) q ∨ Close n T (height m) q then 0 else 1

theorem close_large (row : Row n T) (qp : 0 < Q) (d : q ∣ Q)
    (u : UnitAt (axis T Q) Q) (pg : 0 < z) (big : 8*z^3 ≤ (2:ℤ)^(4*h))
    (c : Close n T h q) : Large (axis T Q) q z := by
  obtain ⟨X,Y,a,b,ne,e⟩ := c
  by_contra f
  let v := shift T q X - shift T q Y
  have l : (q:ℤ) • v = X-Y := shift_sub a b
  have vn : v ≠ 0 := by
    intro r
    rw [r,smul_zero] at l
    exact ne (sub_eq_zero.mp l.symm)
  have p : 0 < (q:ℤ) := by exact_mod_cast Nat.pos_of_dvd_of_pos d qp
  have y := (no_large p pg (u.down (Int.natCast_dvd_natCast.mpr d)) f).2 v (shift_tan row qp d a b) vn
  have r := sz_nonneg (X-Y)
  have bad : (q:ℤ)^4 < (q:ℤ)^4 := calc
    (q:ℤ)^4 = (q:ℤ)^3*q := by ring
    _ < (q:ℤ)^3*(8*z^3*sz v^3) := mul_lt_mul_of_pos_left y (by positivity)
    _ = 8*z^3*sz (X-Y)^3 := by rw [←l,sc_sz,abs_of_pos p];ring
    _ ≤ (2:ℤ)^(4*h)*sz (X-Y)^3 := by gcongr
    _ ≤ (q:ℤ)^4 := e
  exact lt_irrefl _ bad

theorem Reg.close_count (row : Row n T) (a : Reg T S E N b)
    (hm : 65536 ≤ m) (hw : 16 ≤ w) (few : E.card ≤ 2^(w^2)) (room : w^4 ≤ m^3) :
    4*total S b (closeFlag n T m) ≤ S.powerset.card := by
  unfold Reg at a
  have p := modAt.pos (show 0 < b by exact_mod_cast a.pos) (show primes S from a.primes)
  have u := a.unit
  rw [modAt_eq] at u
  have c : 8*threshold w^3 ≤ (2:ℤ)^(4*height m) := by
    rw [threshold,←pow_mul,show (8:ℤ)=2^3 by norm_num,←pow_add,height_eq]
    apply pow_le_pow_right₀ (by decide)
    obtain ⟨_,_,s,t⟩ := monomial hm
    have : 1 ≤ m^3 := one_le_pow₀ (by omega)
    omega
  have t : 4 ≤ (2:ℕ)^target w := by
    apply le_trans (show 4 ≤ (2:ℕ)^2 by decide)
    apply Nat.pow_le_pow_right (by decide)
    have l := Nat.mul_le_mul_right (w^3) hw
    rw [←pow_succ',show (3:ℕ)+1 = 4 by rfl] at l
    have : 1 ≤ w^3 := one_le_pow₀ (by omega)
    unfold target
    omega
  have k : total S b (closeFlag n T m) ≤ #(SCrit.tail (axis T (modAt b S)) b S (threshold w)) := by
    unfold total closeFlag
    rw [←card_filter]
    apply card_le_card
    intro I i
    obtain ⟨j,f⟩ := mem_filter.mp i
    have s := mem_powerset.mp j
    apply mem_tail.mpr
    rw [modAt_eq]
    exact ⟨s,close_large row p (modAt.dvd b s) u (by unfold threshold; positivity) c f⟩
  rw [mul_comm,card_powerset]
  exact (Nat.mul_le_mul k t).trans (a.count hw few)

#print axioms close_large
#print axioms Reg.close_count

end
end ThreeCubesResearch.LC
