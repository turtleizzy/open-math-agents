import Dec29QuadLiftSample

/-! A nonzero first component and a nonzero difference in the second component of the two gradients. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

theorem along_A (X Y : Vec) (a b : ℤ) :
    polar X (mix a b X Y)=a^2*cube X+2*a*b*polar Y X+b^2*polar X Y := by
  unfold polar mix cube
  ring

theorem along_B (X Y : Vec) (a b : ℤ) :
    polar Y (mix a b X Y)=a^2*polar Y X+2*a*b*polar X Y+b^2*cube Y := by
  unfold polar mix cube
  ring

variable {n D t : ℤ} {A : Vec}

theorem Good.first (h : Good n D A) (s : t^2=1) :
    polar (axis n D A) (point n D A t) ≡ 9*(A 0)^2*mass A^3 [ZMOD D] := by
  have v := polar_mod (axis_mod n D A) (point_mod n D A s)
  refine v.trans ?_
  have mul (V : Vec) : polar (A 0^2 • A) V=(A 0)^2*polar A V := by simp [polar];ring
  rw [mul,along_A,h.level,h.pair.right,mul_zero,add_zero,mul_pow (-3*mass A) t,s,mul_one]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(A 0)^2*(t*cube (base A)-n*(A 0^2)^3)^2*n*D^2,?_⟩
  unfold mass
  ring

theorem Good.second (h : Good n D A) :
    polar (base A) (point n D A 1)-polar (base A) (point n D A (-1)) ≡
      12*n*A 0^6*mass A^2 [ZMOD D] := by
  have v (t : ℤ) (s : t^2=1) := polar_mod (A:=base A) (B:=base A)
    (fun _ => Int.ModEq.refl _) (point_mod n D A s)
  refine ((v 1 (by decide)).sub (v (-1) (by decide))).trans ?_
  rw [along_B,along_B,h.pair.right]
  refine Int.modEq_iff_dvd.mpr ⟨0,?_⟩
  unfold mass
  ring

#print axioms Good.first
#print axioms Good.second

end ThreeCubesResearch.QuadLift
