import Dec30QCReturnDouble

/-! A small rational affine line with deep tangency to the cubic yields a small rational approximation. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem line_raw (a : Box p h A) (b : Box p h v) (k : Fit p h n) (d : Fit p h D)
    (dn : D ≠ 0) (c : cube v ≠ 0) (s : 4+j*2 ≤ i) (z : A+t • v=D • U)
    (e : cube U ≡ n [ZMOD (p:ℤ)^i]) (f : (p:ℤ)^i ∣ polar v U) :
    ∃ P E, Raw p j (13*h+31) U P E := by
  have t3 := Fit.lit k.prime (show |(3:ℤ)| ≤ 16 by decide)
  have x : (p:ℤ)^i ∣ FX.Plane.value (cube v) (3*polar A v) (3*polar v A)
      (cube A-D^3*n) t := by
    rw [double_value,z,Stride.cube_scale,← mul_sub]
    exact dvd_mul_of_dvd_right e.symm.dvd _
  have y : (p:ℤ)^i ∣ FX.Plane.slope (cube v) (3*polar A v) (3*polar v A) t := by
    rw [double_slope,z,Stride.polar_scale]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right f _) _
  obtain ⟨r,q,nr,fr,fq,w⟩ := double (b.cube.mono (by omega : 3*h+2 ≤ 6*h+10))
    ((t3.mul (a.polar b)).mono (by omega)) ((t3.mul (b.polar a)).mono (by omega))
    ((a.cube.sub ((d.pow 3).mul k)).mono (by omega)) c s x y
  refine ⟨r • A+q • v,r*D,mul_ne_zero nr dn,(fr.mul d).mono (by omega),
    ((a.scale fr).add (b.scale fq)).mono (by omega),Near.of_dvd ?_⟩
  intro l
  have u := congrFun z l
  rw [show (r • A+q • v) l-((r*D) • U) l=(q-r*t)*v l by
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply] at u ⊢
    linear_combination r*u]
  exact dvd_mul_of_dvd_left w _

#print axioms line_raw

end
end Return

end ThreeCubesResearch.QC
