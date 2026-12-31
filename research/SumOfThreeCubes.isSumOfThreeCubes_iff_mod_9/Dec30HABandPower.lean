import Dec30HABandAssemble

/-! Exact integer exponents for the power improvement over the critical height. -/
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


def second (R u : ℕ) := 2*R-20*u
def height (R u : ℕ) := 4*R-32*u+3
def tiny (R q : ℕ) (X : Vec) := sz X^(9*R) ≤ (q:ℤ)^(12*R+1)

theorem order (a : 1 ≤ u) (e : 24*u ≤ R) :
    (3*R-24*u+2)*(12*R+1) < height R u * (9*R) := by
  unfold height
  zify at a ⊢
  rw [Nat.cast_sub (by omega : 24*u ≤ 3*R),
    Nat.cast_sub (by omega : 32*u ≤ 4*R)]
  push_cast
  linarith

theorem Stage.modulus (v : Stage M N R u h w) (r : 0 < N) (l : b ≤ N) :
    h*b*(N^R*N^R) ≤ N^(3*R-24*u+2) := by
  have j := v.room
  apply (Nat.mul_le_mul_right (N^R*N^R) (Nat.mul_le_mul v.high l)).trans
  rw [←pow_succ,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right r (by omega)

theorem Stage.threshold (v : Stage M N R u h w) (r : 2 ≤ N) (l : b ≤ N)
    (s : tiny R (h*b*(N^R*N^R)) X) : sz X < (N:ℤ)^height R u := by
  by_contra! bad
  have j : ((h*b*(N^R*N^R):ℕ):ℤ) ≤ (N:ℤ)^(3*R-24*u+2) := by
    exact_mod_cast v.modulus (by omega) l
  have z := (pow_le_pow_left₀ (by positivity) bad (9*R)).trans
    (s.trans (pow_le_pow_left₀ (by positivity) j _))
  rw [←pow_mul,←pow_mul] at z
  exact z.not_gt (pow_lt_pow_right₀ (by omega : (1:ℤ)<N) (order v.first v.room))

theorem Stage.edge (v : Stage M N R u h w) (r : 0 < N) :
    ((N:ℤ)^second R u)*(N:ℤ)^height R u*N ≤ ((h*(N^R*N^R):ℕ):ℤ)^2 := by
  have j := v.room
  have a := v.first
  suffices z : N^second R u*N^height R u*N ≤ (h*(N^R*N^R))^2 by exact_mod_cast z
  apply le_trans _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ v.low) 2)
  rw [←pow_add,←pow_succ,←pow_add,←pow_add,←pow_mul]
  apply Nat.pow_le_pow_right r
  unfold second height
  omega

#print axioms Stage.threshold
#print axioms Stage.edge


end Band

end
end ThreeCubesResearch.HA
