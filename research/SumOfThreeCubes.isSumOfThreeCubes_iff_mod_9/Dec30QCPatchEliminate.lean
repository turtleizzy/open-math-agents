import Dec30QCPatchPin
import Dec30QCRotorExtend

/-! At a denominator prime the fifth-power identity forces divisibility of the controlled transverse component. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

variable {u : Vec}

theorem Pole.kill (h : Pole n D A U p B) (e : ∀ i, (B:ℤ) ∣ V i-U i)
    (l : Seven.parallel B u U) (z : Stride.dot u (A-D • V)=0) :
    ∃ i, ∀ j, (B:ℤ) ∣ Block.coeff A i*gap A u j := by
  obtain ⟨i,nz⟩ := h.red p h.pr h.dp
  obtain ⟨b,r⟩ := l
  let W := A-D • U
  have v : ¬(p:ℤ) ∣ W i :=
    fun d => nz ((dvd_sub_left (dvd_mul_of_dvd_left h.dp (U i))).mp d)
  have x : (B:ℤ) ∣ b*polar W U := by
    have m := Seven.dot_dvd (X:=V-U) u e
    have d := Seven.dot_dvd (X:=u-b • Grad U) W r
    rw [show b*polar W U=D*Stride.dot u (V-U)-Stride.dot W (u-b • Grad U) by
      simp only [W,Stride.dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Grad,polar] at z ⊢
      linear_combination z]
    exact dvd_sub (dvd_mul_of_dvd_right m _) d
  have k := (h.cop v).pow_right.dvd_of_dvd_mul_right
    (Block.eliminate (show W=A-D • U from rfl) h.top h.plane h.val x i)
  have y (j : Fin 3) : (B:ℤ) ∣ Block.coeff A i*u j := by
    rw [show Block.coeff A i*u j=Block.coeff A i*(u j-b*U j^2)+b*Block.coeff A i*U j^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_right (r j) _) (dvd_mul_of_dvd_left k _)
  refine ⟨i,fun j => ?_⟩
  rw [show Block.coeff A i*gap A u j=
    A 0^2*(Block.coeff A i*u j)-(Block.coeff A i*u 0)*A j^2 by unfold gap;ring]
  exact dvd_sub (dvd_mul_of_dvd_right (y j) _) (dvd_mul_of_dvd_left (y 0) _)

theorem Screen.nonvanishing (s : Screen n T D A d X R Z) (i : Fin 3) : Block.coeff A i ≠ 0 := by
  have nz : cube A ≠ 0 := s.level.symm ▸ mul_ne_zero s.nn (pow_ne_zero 3 s.dn)
  have ne (z : ℤ) : cube A-z^3 ≠ 0 :=
    sub_ne_zero.mpr fun e => Rotor.nocube_scale s.nc s.dn z (e.symm.trans s.level)
  exact mul_ne_zero (mul_ne_zero nz (ne _)) (ne _)

theorem Screen.small_gap (s : Screen n T D A d X R Z)
    (b : Range R Q) (v0 : Projected A U v n.natAbs L Q) (l : L ≤ R) (m : r ≤ Z^95)
    (i j : Fin 3) : |Block.coeff A i*(r:ℤ)*gap A v j| < (↑(Q^2:ℕ):ℤ) := by
  have e : (r:ℤ) ≤ R := by exact_mod_cast m.trans s.frame.aux
  have c : 10*(n.natAbs:ℤ)^2 ≤ R := by exact_mod_cast s.cost.trans s.frame.xr
  have g : |gap A v j| ≤ (R:ℤ)*R*Q :=
    (v0.bound j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul c (by exact_mod_cast l) (by positivity) (by positivity)) (by positivity))
  have w : (R:ℤ)^17 < Q := by exact_mod_cast
    ((Nat.pow_le_pow_right s.frame.rpos (by decide : 17 ≤ 100)).trans_lt b.lo)
  rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg r),Nat.cast_pow]
  apply (mul_le_mul (mul_le_mul (s.coeff i) e (by positivity) (by positivity)) g
    (abs_nonneg _) (by positivity)).trans_lt
  have := b.pq
  rw [show (R:ℤ)^14*R*(R*R*Q)=(R:ℤ)^17*Q by ring,sq]
  exact mul_lt_mul_of_pos_right w (by positivity)

#print axioms Pole.kill
#print axioms Screen.small_gap

end
end Patch

end ThreeCubesResearch.QC
