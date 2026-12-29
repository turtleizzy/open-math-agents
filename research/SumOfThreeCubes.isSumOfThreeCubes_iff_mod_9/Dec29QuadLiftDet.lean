import Dec29QuadLiftGradient

/-! The constant and linear terms of the two restricted gradients give a nonsingular matrix. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

variable {n D a b c d x y : ℤ} {A : Vec}

theorem Good.not_dvd (h : Good n D A) (g : IsCoprime D x) : ¬D∣x := by
  intro z
  have r := Int.isCoprime_iff_nat_coprime.mp g
  have e := Nat.Coprime.of_dvd_right (Int.natAbs_dvd_natAbs.mpr z) r
  simp [Nat.Coprime] at e
  exact h.big.ne e.symm

theorem determinant (e : a+1*b ≡ x [ZMOD D]) (f : a+ -1*b ≡ x [ZMOD D])
    (g : (c+1*d)-(c+ -1*d) ≡ y [ZMOD D]) (nz : ¬D∣x*y) :
    c*(-b)-(-a)*d ≠ 0 := by
  intro z
  apply nz
  have w := (f.mul_right (c+1*d)).sub (e.mul_right (c+ -1*d))
  have u : (0:ℤ) ≡ x*y [ZMOD D] := by
    rw [show (a+ -1*b)*(c+1*d)-(a+1*b)*(c+ -1*d)=0 by linear_combination 2*z,
      ←mul_sub] at w
    exact w.trans (g.mul_left x)
  simpa using u.dvd

theorem Good.det (h : Good n D A)
    (e : ∀ t, polar (axis n D A) (point n D A t) ≡ a+t*b [ZMOD t^2-disc D])
    (f : ∀ t, polar (base A) (point n D A t) ≡ c+t*d [ZMOD t^2-disc D]) :
    c*(-b)-(-a)*d ≠ 0 := by
  have r (t : ℤ) (s : t^2=1) : D ∣ t^2-disc D := ⟨D,by rw [s,disc];ring⟩
  have p (t : ℤ) (s : t^2=1) : a+t*b ≡ 9*A 0^2*mass A^3 [ZMOD D] :=
    (Int.modEq_iff_dvd.mpr ((r t s).trans (e t).dvd)).symm.trans (h.first s)
  have q (t : ℤ) (s : t^2=1) : c+t*d ≡ polar (base A) (point n D A t) [ZMOD D] :=
    (Int.modEq_iff_dvd.mpr ((r t s).trans (f t).dvd)).symm
  refine determinant (p 1 (by decide)) (p (-1) (by decide))
    (((q 1 (by decide)).sub (q (-1) (by decide))).trans h.second) (h.not_dvd ?_)
  have k : IsCoprime D 9 := by rw [show (9:ℤ)=3^2 by decide];exact h.three.pow_right
  have v : IsCoprime D 12 := by
    rw [show (12:ℤ)=2^2*3 by decide]
    exact h.two.pow_right.mul_right h.three
  exact ((k.mul_right (h.units 0).pow_right).mul_right h.mass_unit.pow_right).mul_right
    (((v.mul_right h.unit).mul_right (h.units 0).pow_right).mul_right h.mass_unit.pow_right)

#print axioms determinant
#print axioms Good.det

end ThreeCubesResearch.QuadLift
