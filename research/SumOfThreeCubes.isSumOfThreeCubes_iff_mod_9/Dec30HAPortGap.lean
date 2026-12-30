import Dec30HAPortReading

/-! The short reading of a displacement in the center plane vanishes unless the displacement is at least of order Q. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Port

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}


def direct (A : Vec) : Vec →ₗ[ℤ] ℤ :=
  { toFun := fun v => polar v A
    map_add' := by intro v w; simp only [polar,Pi.add_apply];ring
    map_smul' := by intro b v; simp [polar];ring }

def transverse (l : Fin 3) (x y : ℤ) : Vec →ₗ[ℤ] ℤ :=
  { toFun := reading l x y
    map_add' := by intro v w;simp only [reading,Pi.add_apply];ring
    map_smul' := by intro b v;simp [reading];ring }

def cost (A : Vec) (l : Fin 3) := 3+9*sz A^2+6*|Block.coeff A l|

theorem cost_pos (A : Vec) (l : Fin 3) : 0 < cost A l := by unfold cost;positivity

theorem cost_ge (A : Vec) (l : Fin 3) :
    2 ≤ cost A l ∧ 9*sz A^2 ≤ cost A l ∧ 6*|Block.coeff A l| ≤ cost A l ∧
      |Block.coeff A l| ≤ cost A l := by
  unfold cost
  have := sq_nonneg (sz A)
  have := abs_nonneg (Block.coeff A l)
  omega

structure Projected (D : ℤ) (A U : Vec) (Q : ℕ) (C : ℤ) (f : Vec →ₗ[ℤ] ℤ) : Prop where
  nz : ¬((Q*Q:ℕ):ℤ) ∣ f (offset D A U)
  bound : ∀ V : Vec, |f V| ≤ C*Q*sz V
  gap : ∀ V : Vec, polar V A=0 → ((Q*Q:ℕ):ℤ) ∣ 3*polar V U →
    f V ≠ 0 → (Q:ℤ) ≤ C*sz V

theorem projected_gap (eq : cube A=n*D^3) (top : (B:ℤ) ∣ cube U-n)
    (a : (B:ℤ) ∣ polar (offset D A U) A) (u : IsCoprime (B:ℤ) (A l))
    (d : (B:ℤ) ∣ D^k) (nz : Block.coeff A l ≠ 0) (h : Aligned A U l B x y)
    (r : |x| ≤ (Q:ℤ)) (s : |y| ≤ (Q:ℤ)) (g : B=Q*Q) (p : 0 < Q)
    (e : polar V A=0) (v : (B:ℤ) ∣ 3*polar V U) (j : reading l x y V ≠ 0) :
    (Q:ℤ) ≤ cost A l * sz V := by
  let W := offset D A U
  have b : (B:ℤ) ∣ 3*skew A U l V := by
    unfold skew
    rw [e,mul_zero,sub_zero,mul_left_comm]
    exact dvd_mul_of_dvd_right v _
  have m : (B:ℤ) ∣ 3*reading l x y V * skew A U l W := by
    have z := dvd_add (dvd_mul_of_dvd_right (h.cross V W) 3)
      (dvd_mul_of_dvd_right b (reading l x y W))
    rw [show 3*reading l x y V * skew A U l W =
        3*(reading l x y V * skew A U l W - reading l x y W * skew A U l V)
          + reading l x y W * (3*skew A U l V) by ring]
    exact z
  have t := skew_cancel eq top a u d m
  have j' := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (mul_ne_zero (by decide) j) nz))
    ((dvd_abs ..).mpr t)
  rw [g,Nat.cast_mul,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<3)] at j'
  have y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (reading_size l r s V) (by decide : (0:ℤ) ≤ 3)) (abs_nonneg (Block.coeff A l))
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<Q by exact_mod_cast p)
  refine (j'.trans y).trans ?_
  rw [show 3*(2*(Q:ℤ)*sz V)*|Block.coeff A l|=
    (Q:ℤ)*(6*|Block.coeff A l| *sz V) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (cost_ge A l).2.2.1 (sz_nonneg _)) (by positivity)

#print axioms projected_gap


end Port

end
end ThreeCubesResearch.HA
