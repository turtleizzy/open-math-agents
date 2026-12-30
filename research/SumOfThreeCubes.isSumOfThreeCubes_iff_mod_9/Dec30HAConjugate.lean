import Dec30HASharp

/-! The two conjugate gradient readings disagree by a unit at every pole of an anchor. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice LC
variable {X Y U V R : Vec} {t : ℤ}

theorem denom_class (n D : ℤ) (A : Vec) (s : t^2=1) :
    denom n D A t ≡ -3*mass A * (A 0)^2 [ZMOD D] := by
  have v := polar_mod (A:=A) (B:=A) (fun _ => Int.ModEq.refl _) (move_mod n D t A)
  rw [polar_scale,s,one_mul] at v
  have z : n*D*(A 0^2)^2 ≡ 0 [ZMOD D] := Int.modEq_iff_dvd.mpr ⟨-n*(A 0^2)^2,by ring⟩
  have e : w n D A t ≡ -3*mass A [ZMOD D] := by
    have k := v.sub z
    rw [sub_zero] at k
    exact k.mul_left _
  have f : QuadLift.f n D A t * D ≡ 0 [ZMOD D] :=
    Int.modEq_iff_dvd.mpr ⟨-QuadLift.f n D A t,by ring⟩
  exact (f.add (e.mul_right _)).trans (by rw [zero_add])

theorem gradient_pair (h : Good n D A) :
    polar A (point n D A 1) ≡ polar A (point n D A (-1)) [ZMOD D] := by
  have e (t) := polar_mod (axis_mod n D A) (U:=point n D A t) (V:=point n D A t)
    (fun _ => Int.ModEq.refl _)
  have u := (e 1).symm.trans (((h.first (t:=1) (by decide)).trans
    (h.first (t:= -1) (by decide)).symm).trans (e (-1)))
  have r (R : Vec) : polar (A 0^2 • A) R=(A 0)^2*polar A R := by simp [polar];ring
  rw [r,r] at u
  apply Int.modEq_iff_dvd.mpr
  apply ((h.units 0).pow_right (n:=2)).dvd_of_dvd_mul_left
  rw [mul_sub]
  exact u.dvd

def residueDiff (n D : ℤ) (A : Vec) :=
  (polar (point n D A 1) (point n D A 1)-polar (point n D A 1) (point n D A (-1))) -
    n*denom n D A 1*(denom n D A 1^2-denom n D A (-1)^2)

theorem diff_unit (h : Good n D A) : IsCoprime D (residueDiff n D A) := by
  let r := cube (QuadLift.base A)-n*(A 0^2)^3
  let b := -3*mass A
  have v (R : Vec) :
      polar (point n D A 1) R ≡ r*polar A R + b*polar (QuadLift.base A) R [ZMOD D] := by
    have m := polar_mod (point_mod n D A (t:=1) (by decide)) (U:=R) (V:=R)
      (fun _ => Int.ModEq.refl _)
    rw [mix_polar,one_mul,mul_one] at m
    exact m
  have e := (v (point n D A 1)).sub (v (point n D A (-1)))
  have l := (gradient_pair h).mul_left r
  have a := (denom_class n D A (t:=1) (by decide)).trans
    (denom_class n D A (t:= -1) (by decide)).symm
  have k : residueDiff n D A ≡ b*(12*n*A 0^6*mass A^2) [ZMOD D] := by
    have c := ((a.pow 2).sub (Int.ModEq.refl (denom n D A (-1)^2))).mul_left (n*denom n D A 1)
    rw [sub_self,mul_zero] at c
    refine (e.sub c).trans ?_
    rw [sub_zero,add_sub_add_comm]
    have u := l.sub (Int.ModEq.refl (r*polar A (point n D A (-1))))
    rw [sub_self] at u
    rw [←mul_sub b]
    exact (u.add (h.second.mul_left b)).trans (by rw [zero_add])
  have twelve : IsCoprime D 12 := by
    rw [show (12:ℤ)=2^2*3 by decide]
    exact h.two.pow_right.mul_right h.three
  have c : IsCoprime D b := h.three.neg_right.mul_right h.mass_unit
  obtain ⟨j,w⟩ := k.symm.dvd
  rw [sub_eq_iff_eq_add'.mp w]
  exact (c.mul_right (((twelve.mul_right h.unit).mul_right
    (h.units 0).pow_right).mul_right h.mass_unit.pow_right)).add_mul_left_right j

#print axioms diff_unit

end
end ThreeCubesResearch.HA
