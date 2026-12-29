import Dec29QuadLiftFunction

/-! Coprime endpoint denominators along the chosen local branch. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

variable {n D t : ℤ} {A : Vec}

def mass (A : Vec) := polar A (base A)

theorem Good.mass_unit (h : Good n D A) : IsCoprime D (mass A) := by
  have b : IsCoprime D (-(A 0*A 1*A 2^3)) :=
    (((h.units 0).mul_right (h.units 1)).mul_right (h.units 2).pow_right).neg_right
  have v : mass A= -(A 0*A 1*A 2^3)+D*(A 0*A 1*n*D^2) := by
    have c := h.level
    unfold cube at c
    change A 0*(A 1^2)^2+A 1*(-A 0^2)^2+A 2*0^2=_
    linear_combination A 0*A 1*c
  rw [v];exact b.add_mul_left_right _

theorem w_one (n D : ℤ) (A : Vec) : w n D A 1 ≡ -3*mass A [ZMOD D] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨3*(2*A 0*A 1^2*n*D+A 0*n^2*D^3-n*A 0^4),?_⟩
  change -3*(A 0*(A 1^2)^2+A 1*(-A 0^2)^2+A 2*0^2) -
    -3*(A 0*(n*D^2+1*A 1^2)^2+A 1*(1*(-A 0^2))^2+A 2*0^2-n*D*(A 0^2)^2)=_
  ring

theorem Good.chord (h : Good n D A) (p : D ∣ t-1) :
    Chord n D (denom n D A t) A (point n D A t) := by
  have m : w n D A 1 ≡ w n D A t [ZMOD D] :=
    (w_int (δ:=disc D)).stable (Int.modEq_iff_dvd.mpr p)
  obtain ⟨k,v⟩ := ((w_one n D A).symm.trans m).dvd
  have z : IsCoprime D (w n D A t) := by
    rw [sub_eq_iff_eq_add'.mp v]
    exact (h.three.neg_right.mul_right h.mass_unit).add_mul_left_right k
  exact intersect h.level (tangent n D A t) (f:=f n D A t) rfl rfl (z.mul_right (h.units 0).pow_right)

#print axioms Good.mass_unit
#print axioms Good.chord

end ThreeCubesResearch.QuadLift
