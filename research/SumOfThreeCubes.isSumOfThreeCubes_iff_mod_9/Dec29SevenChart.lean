import Dec29QuadLiftGradient

/-! The three components of the normalized gradient before division on the moving tangent curve. -/
namespace ThreeCubesResearch.Seven

open Stride Splice QuadLift

variable {n D s : ℤ} {A : Vec}

theorem moving (n D s : ℤ) (A : Vec) :
    Same D (point n D A s)
      (mix (s^3*cube (QuadLift.base A)-n*(A 0^2)^3) (-3*mass A*s^3) A (QuadLift.base A)) := by
  have m := move_mod n D s A
  have u := cube_mod m
  rw [cube_scale] at u
  have v := polar_mod (A:=A) (B:=A) (fun _ => Int.ModEq.refl _) m
  rw [polar_scale] at v
  have z : n*D*(A 0^2)^2 ≡ 0 [ZMOD D] := Int.modEq_iff_dvd.mpr ⟨-n*(A 0^2)^2,by ring⟩
  have e : w n D A s ≡ -3*(s^2*mass A) [ZMOD D] := by
    have k := v.sub z
    rw [sub_zero] at k
    exact k.mul_left _
  have r : f n D A s ≡ s^3*cube (QuadLift.base A)-n*(A 0^2)^3 [ZMOD D] :=
    u.sub (Int.ModEq.refl _)
  intro i
  have x := (r.mul_right (A i)).add (e.mul (m i))
  rw [Pi.smul_apply,smul_eq_mul,show -3*(s^2*mass A)*(s*QuadLift.base A i)=
    -3*mass A*s^3*QuadLift.base A i by ring] at x
  exact x

theorem chart_first (h : Good n D A) (s : ℤ) :
    polar (axis n D A) (point n D A s) ≡ 9*A 0^2*mass A^3*s^6 [ZMOD D] := by
  refine (polar_mod (axis_mod n D A) (moving n D s A)).trans ?_
  have mul (V : Vec) : polar (A 0^2 • A) V=(A 0)^2*polar A V := by simp [polar];ring
  rw [mul,along_A,h.level,h.pair.right]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(A 0)^2*(s^3*cube (QuadLift.base A)-n*(A 0^2)^3)^2*n*D^2,?_⟩
  unfold mass
  ring

theorem chart_second (h : Good n D A) (s : ℤ) :
    polar (QuadLift.base A) (point n D A s) ≡
      3*mass A^2*cube (QuadLift.base A)*s^6+6*n*A 0^6*mass A^2*s^3 [ZMOD D] := by
  refine (polar_mod (A:=QuadLift.base A) (B:=QuadLift.base A)
    (fun _ => Int.ModEq.refl _) (moving n D s A)).trans ?_
  rw [along_B,h.pair.right]
  refine Int.modEq_iff_dvd.mpr ⟨0,?_⟩
  unfold mass
  ring

theorem chart_third (n D s : ℤ) (A : Vec) :
    (point n D A s 2)^2 ≡ A 2^2*(s^3*cube (QuadLift.base A)-n*(A 0^2)^3)^2 [ZMOD D] := by
  refine ((moving n D s A 2).pow 2).trans ?_
  refine Int.modEq_iff_dvd.mpr ⟨0,?_⟩
  simp [mix,QuadLift.base]
  ring

#print axioms moving
#print axioms chart_first
#print axioms chart_second
#print axioms chart_third

end ThreeCubesResearch.Seven
