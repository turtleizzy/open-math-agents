import Dec30LCMoment

/-! Separation in the parent congruence class from a bound on the homogeneous gaps. -/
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

def Apart (n : ℤ) (T : ℕ → Vec) (h q : ℕ) :=
  ∀ X Y, Hit n T q X → Hit n T q Y → Tiny h q X → Tiny h q Y → X = Y

theorem apart_of_gap (row : Row n T) (qp : 0 < Q) (d : q ∣ Q)
    (u : UnitAt (axis T Q) Q) (pg : 0 < z)
    (g : ¬ Large (axis T Q) q z) (big : 64*z^3 ≤ (2:ℤ)^(4*h)) :
    Apart n T h q := by
  intro X Y a c e f
  by_contra ne
  let v := shift T q X - shift T q Y
  have p : 0 < (q:ℤ) := by exact_mod_cast Nat.pos_of_dvd_of_pos d qp
  have l : (q:ℤ) • v = X-Y := shift_sub a c
  have t := shift_tan row qp d a c
  have vn : v ≠ 0 := by
    rintro n
    rw [n,smul_zero] at l
    exact ne (sub_eq_zero.mp l.symm)
  have y := (no_large p pg (u.down (Int.natCast_dvd_natCast.mpr d)) g).2 v t vn
  have w : (q:ℤ)*sz v ≤ 2*max (sz X) (sz Y) := by
    have r := congrArg sz l
    rw [sc_sz,abs_of_pos p] at r
    rw [r]
    exact (sub_sz _ _).trans (by omega)
  have r := sz_nonneg v
  have s := sz_nonneg X
  have upper : (2:ℤ)^(4*h)*(max (sz X) (sz Y))^3 ≤ (q:ℤ)^4 := by
    rcases max_choice (sz X) (sz Y) with j|j
    · rw [j]; exact e
    · rw [j]; exact f
  have bad : (q:ℤ)^4 < (q:ℤ)^4 := calc
    (q:ℤ)^4 = (q:ℤ)^3*q := by ring
    _ < (q:ℤ)^3*(8*z^3*sz v^3) := mul_lt_mul_of_pos_left y (by positivity)
    _ = 8*z^3*((q:ℤ)*sz v)^3 := by ring
    _ ≤ 8*z^3*(2*max (sz X) (sz Y))^3 := by gcongr
    _ = 64*z^3*(max (sz X) (sz Y))^3 := by ring
    _ ≤ (2:ℤ)^(4*h)*(max (sz X) (sz Y))^3 := by gcongr
    _ ≤ (q:ℤ)^4 := upper
  exact lt_irrefl _ bad

theorem Reg.apart (row : Row n T) (a : Reg T S E N b) (i : I ⊆ S)
    (big : 6+3*(N+1)^4 ≤ 4*h) : Apart n T h (modAt b I) := by
  unfold Reg at a
  have g := a.top I i
  have u := a.unit
  rw [modAt_eq] at g u
  refine apart_of_gap row (modAt.pos (by exact_mod_cast a.pos) a.primes) (modAt.dvd b i)
    u (by unfold threshold; positivity) g ?_
  rw [threshold,←pow_mul,mul_comm ((N+1)^4),show (64:ℤ)=2^6 by norm_num,←pow_add]
  exact pow_le_pow_right₀ (by decide) big

#print axioms apart_of_gap
#print axioms Reg.apart

end
end ThreeCubesResearch.LC
