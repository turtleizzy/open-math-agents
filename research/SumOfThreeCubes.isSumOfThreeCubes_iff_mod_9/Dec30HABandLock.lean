import Dec30HABandPower

/-! All successful multipliers up to N force exactly the same nonzero bounded label in a fixed row. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Band

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}
open Port
variable {R G N H s u h : ℕ} {w z' : ℤ}


variable {F : Vec → ℤ}

def Core (R N u h : ℕ) (n : ℤ) (T : ℕ → Vec) (X : Vec) :=
  Hit n T (h*1*(N^R*N^R)) X ∧ sz X < (N:ℤ)^height R u

theorem Stage.core (v : Stage M N R u h w) (row : Row n T) (r : 2 ≤ N)
    (p : 0 < b) (l : b ≤ N) (z : Hit n T (h*b*(N^R*N^R)) X)
    (s : tiny R (h*b*(N^R*N^R)) X) : Core R N u h n T X := by
  have np : 0 < N := by omega
  have hp := v.pos np
  exact ⟨Hit.down row z (by positivity) (Nat.mul_dvd_mul_right
    (Nat.mul_dvd_mul_left h (one_dvd b)) _),v.threshold r l s⟩

theorem Stage.lock (v : Stage M N R u h w) (r : 2 ≤ N) (c : 0 < C) (l : 2*C ≤ (N:ℤ))
    (a : Label n C M (N^R) (N^second R u) h T F)
    (x : Core R N u h n T X) (y : Core R N u h n T Y) : F X = F Y := by
  by_contra ne
  have q := a.gap 1 (by decide) (by simp) X Y x.1 y.1 ne
  rw [mul_one,←sq] at q
  have t := (v.edge (by omega)).trans q
  rw [Nat.cast_pow] at t
  have p : (0:ℤ) < N := by omega
  apply t.not_gt
  have e : sz X+sz Y < 2*(N:ℤ)^height R u := by linarith only [x.2,y.2]
  have s := mul_lt_mul_of_pos_left e (show (0:ℤ) < C*(N:ℤ)^second R u by positivity)
  exact s.trans_le ((show C*(N:ℤ)^second R u*(2*(N:ℤ)^height R u)=
    (N:ℤ)^second R u*(N:ℤ)^height R u*(2*C) by ring).trans_le
      (mul_le_mul_of_nonneg_left l (by positivity)))

theorem Stage.bound (v : Stage M N R u h w) (r : 2 ≤ N) (c : 0 < C) (l : 2*C ≤ (N:ℤ))
    (a : Label n C M (N^R) (N^second R u) h T F)
    (x : Core R N u h n T X) : F X ≠ 0 ∧ |F X| ≤ (N:ℤ)^(6*R) := by
  obtain ⟨ne,_,t⟩ := a.tag 1 (by decide) (by simp) X x.1
  refine ⟨ne,t.trans ?_⟩
  have s : 1+sz X ≤ (N:ℤ)^height R u := by have := x.2;omega
  rw [Nat.cast_pow]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (show C ≤ (N:ℤ) by omega) (by positivity))
    s (by have := sz_nonneg X;omega) (by positivity)).trans
  rw [←pow_succ',←pow_add]
  have k := v.room
  have j := v.first
  apply pow_le_pow_right₀ (by omega)
  unfold second height
  omega

#print axioms Stage.lock
#print axioms Stage.bound


end Band

end
end ThreeCubesResearch.HA
