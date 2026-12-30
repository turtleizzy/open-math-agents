import Dec30HAPortChoose

/-! A projected integer tag rules out connected clusters of small hits unless a fixed common factor survives. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Port

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}


structure Center (n D : ℤ) (A : Vec) (M p : ℕ) (l : Fin 3) (T : ℕ → Vec) : Prop where
  row : Row n T
  nz : D ≠ 0
  level : cube A = n*D^3
  pole : (p:ℤ) ∣ D
  unit : ¬ (p:ℤ) ∣ A l
  away : ∀ g : ℕ, 0 < g → M.Coprime g → Same g (D • T g) A

def fee (D : ℤ) (A : Vec) (l : Fin 3) := cost A l * (1+sz A+|D|)

theorem cost_le_fee (D : ℤ) (A : Vec) (l : Fin 3) : cost A l ≤ fee D A l := by
  exact le_mul_of_one_le_right (cost_pos A l).le (by linarith [sz_nonneg A,abs_nonneg D])

theorem fee_pos (D : ℤ) (A : Vec) (l : Fin 3) : 0 < fee D A l :=
  (cost_pos A l).trans_le (cost_le_fee ..)

structure Test (n C : ℤ) (M Q : ℕ) (T : ℕ → Vec) (F : Vec → ℤ) : Prop where
  tag : ∀ g : ℕ, 0 < g → M.Coprime g → ∀ X, Hit n T (g*(Q*Q)) X →
    F X ≠ 0 ∧ (g:ℤ) ∣ F X ∧ |F X| ≤ C*Q*(1+sz X)
  gap : ∀ g : ℕ, 0 < g → M.Coprime g → ∀ X Y, Hit n T (g*(Q*Q)) X →
    Hit n T (g*(Q*Q)) Y → F X ≠ F Y →
    (min g Q:ℕ)*((g*(Q*Q):ℕ):ℤ) ≤ C*(sz X+sz Y)

theorem Center.classes (h : Center n D A M p l T) (gp : 0 < g) (co : M.Coprime g)
    (bp : 0 < B) (u : Hit n T (g*B) X) :
    Same g (D • X) A ∧ Same B X (T B) := by
  have w := Hit.down h.row u (Nat.mul_pos gp bp) (dvd_mul_right g B)
  have v := Hit.down h.row u (Nat.mul_pos gp bp) (dvd_mul_left B g)
  exact ⟨fun i => ((Int.modEq_iff_dvd.mpr (w.residue i)).symm.mul_left D).trans
    (h.away g gp co i),fun i => (Int.modEq_iff_dvd.mpr (v.residue i)).symm⟩

theorem Center.evaluate (h : Center n D A M p l T) (qp : 0 < Q) {f : Vec →ₗ[ℤ] ℤ}
    (e : Projected D A (T (Q*Q)) Q (cost A l) f) (gp : 0 < g) (co : M.Coprime g)
    (u : Hit n T (g*(Q*Q)) X) :
    f (offset D A X) ≠ 0 ∧ (g:ℤ) ∣ f (offset D A X) ∧
    |f (offset D A X)| ≤ fee D A l*Q*(1+sz X) := by
  obtain ⟨t,b⟩ := h.classes gp co (Nat.mul_pos qp qp) u
  refine ⟨?_,lin_div (fun i => (t i).dvd),?_⟩
  · intro z
    apply e.nz
    have v : ((Q*Q:ℕ):ℤ) ∣ f (offset D A X - offset D A (T (Q*Q))) := by
      apply lin_div
      intro i
      rw [Pi.sub_apply]
      change _ ∣ A i-D*X i-(A i-D*T (Q*Q) i)
      rw [sub_sub_sub_cancel_left,←mul_sub]
      exact dvd_mul_of_dvd_right (b i).dvd _
    simpa [map_sub,z] using v
  have l' : sz (offset D A X) ≤ (1+sz A+|D|)*(1+sz X) := by
    apply (sub_sz _ _).trans
    rw [sc_sz]
    nlinarith only [sz_nonneg X,mul_nonneg (sz_nonneg A) (sz_nonneg X),abs_nonneg D]
  apply (e.bound _).trans
  have c := cost_pos A l
  exact (mul_le_mul_of_nonneg_left l' (by positivity : (0:ℤ) ≤ cost A l*Q)).trans_eq
    (by unfold fee;ring)

#print axioms Center.evaluate


end Port

end
end ThreeCubesResearch.HA
