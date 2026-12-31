import Dec30HABandForm

/-! Uniform comparison of the lifted label across moduli containing a common multiplier. -/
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


structure Label (n C : ℤ) (M Q H h : ℕ) (T : ℕ → Vec) (F : Vec → ℤ) : Prop where
  tag : ∀ g : ℕ, 0 < g → M.Coprime g → ∀ X, Hit n T (h*g*(Q*Q)) X →
    F X ≠ 0 ∧ (g:ℤ) ∣ F X ∧ |F X| ≤ C*H*(1+sz X)
  gap : ∀ g : ℕ, 0 < g → M.Coprime g → ∀ X Y, Hit n T (h*g*(Q*Q)) X →
    Hit n T (h*g*(Q*Q)) Y → F X ≠ F Y →
    ((h*(Q*Q):ℕ):ℤ)*((h*g*(Q*Q):ℕ):ℤ) ≤ C*H*(sz X+sz Y)

theorem Label.weaken {F : Vec → ℤ} (t : Label n D M Q H h T F) (c : D ≤ C) :
    Label n C M Q H h T F := by
  constructor
  · intro g gp co X u
    obtain ⟨j,d,z⟩ := t.tag g gp co X u
    exact ⟨j,d,z.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right c (by positivity)) (by have := sz_nonneg X;omega))⟩
  intro g gp co X Y u v ne
  exact (t.gap g gp co X Y u v ne).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (by positivity))
      (add_nonneg (sz_nonneg X) (sz_nonneg Y)))

theorem evaluate (a : Center n D A M p l T) (qp : 0 < Q) (hp : 0 < h)
    (ac : M.Coprime h) (f : Vec →ₗ[ℤ] ℤ)
    (ne : ¬((Q*Q:ℕ):ℤ) ∣ f (offset D A (T (Q*Q))))
    (tr : ∀ V, ((Q*Q:ℕ):ℤ) ∣ 3*polar V (T (Q*Q)) → (h:ℤ) ∣ 3*polar V A →
      ((h*(Q*Q):ℕ):ℤ) ∣ 3*f V)
    (bound : ∀ V, |3*f V| ≤ Port.cost A l*H*sz V) :
    Label n (fee D A l) M Q H h T (fun X => f (offset D A X)) := by
  have bp := Nat.mul_pos qp qp
  have c := Port.cost_pos A l
  constructor
  · intro g gp co X b
    obtain ⟨t,d⟩ := a.classes (Nat.mul_pos hp gp) (ac.mul_right co) bp b
    refine ⟨?_,?_,?_⟩
    · intro z
      apply ne
      have v : ((Q*Q:ℕ):ℤ) ∣ f (offset D A X - offset D A (T (Q*Q))) := by
        apply lin_div
        intro i
        rw [Pi.sub_apply]
        change _ ∣ A i-D*X i-(A i-D*T (Q*Q) i)
        rw [sub_sub_sub_cancel_left,←mul_sub]
        exact dvd_mul_of_dvd_right (d i).dvd _
      simpa [map_sub,z] using v
    · exact (Int.natCast_dvd_natCast.mpr (dvd_mul_left g h)).trans (lin_div (fun i => (t i).dvd))
    have l' : sz (offset D A X) ≤ (1+sz A+|D|)*(1+sz X) := by
      apply (sub_sz _ _).trans
      rw [sc_sz]
      nlinarith only [sz_nonneg X,mul_nonneg (sz_nonneg A) (sz_nonneg X),abs_nonneg D]
    have r := bound (offset D A X)
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)] at r
    have j := r.trans (mul_le_mul_of_nonneg_left l' (by positivity))
    unfold fee
    linarith only [j,abs_nonneg (f (offset D A X))]
  intro g gp co X Y b d e
  obtain ⟨z,w⟩ := a.classes (Nat.mul_pos hp gp) (ac.mul_right co) bp b
  obtain ⟨V,_,v,r⟩ := hit_displacement (Nat.mul_pos (Nat.mul_pos hp gp) bp)
    b d (by rintro rfl; exact e rfl)
  have n := lin_gap e v
  rw [Nat.cast_mul] at r
  have u : ((Q*Q:ℕ):ℤ) ∣ 3*polar V X := (dvd_mul_left ..).trans r
  have k := (polar_mod (A:=V) (B:=V) (fun _ => Int.ModEq.refl _) w).mul_left 3
  have y : (h:ℤ) ∣ 3*polar V A :=
    (Int.natCast_dvd_natCast.mpr (dvd_mul_right h g)).trans
      (polar_transfer z ((dvd_mul_right ..).trans r))
  have j := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by decide) n))
    ((dvd_abs ..).mpr (tr V (k.dvd_iff.mp u) y))
  have t : ((h*g*(Q*Q):ℕ):ℤ)*sz V ≤ sz X+sz Y := by
    rw [←abs_of_nonneg (Int.natCast_nonneg (h*g*(Q*Q))),←sc_sz,v,add_comm]
    exact sub_sz _ _
  apply (mul_le_mul_of_nonneg_right (j.trans (bound V))
    (Int.natCast_nonneg (h*g*(Q*Q)))).trans
  rw [mul_assoc,mul_comm (sz V)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (cost_le_fee ..) (by positivity)) t
    (mul_nonneg (by positivity) (sz_nonneg _)) (by have := fee_pos D A l;positivity)

#print axioms evaluate


end Band

end
end ThreeCubesResearch.HA
