import Dec30QCLocalPoint

/-! Approximate multiple roots also recover a rational point when the leading cubic vanishes. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

open FX.Plane

theorem any_double (a : Fit p h l) (b : Fit p h x) (c : Fit p h y) (d : Fit p h z)
    (nz : ¬ (l=0 ∧ x=0 ∧ y=0 ∧ z=0)) (small : h < i) (s : 4+j*2 ≤ i)
    (e : (p:ℤ)^i ∣ value l x y z t) (f : (p:ℤ)^i ∣ slope l x y t) :
    ∃ D E : ℤ, D ≠ 0 ∧ Fit p (2*h+10) D ∧ Fit p (2*h+10) E ∧ (p:ℤ)^j ∣ E-D*t := by
  by_cases nl : l=0
  · subst l
    by_cases nx : x=0
    · subst x
      have r : y=0 := c.cut small (by simpa [FX.Plane.slope] using f)
      subst y
      have g : z=0 := d.cut small (by simpa [value] using e)
      exact (nz ⟨rfl,rfl,rfl,g⟩).elim
    have u := Fit.lit a.prime (show |(2:ℤ)| ≤ 16 by decide)
    refine ⟨2*x,-y,mul_ne_zero (by decide) nx,(u.mul b).mono (by omega),c.neg.mono (by omega),?_⟩
    rw [show -y-2*x*t= -slope 0 x y t by unfold FX.Plane.slope;ring,dvd_neg]
    exact (pow_dvd_pow _ (show j ≤ i by omega)).trans f
  exact double a b c d nl s e f

theorem line_any (a : Box p h A) (b : Box p h v) (k : Fit p h n) (d : Fit p h D)
    (dn : D ≠ 0) (nc : ∀ z : ℤ, z^3 ≠ n) (v0 : v ≠ 0) (g : 6*h+10 < i) (s : 4+j*2 ≤ i) (z : A+t • v=D • U)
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
  have nz : ¬ (cube v=0 ∧ 3*polar A v=0 ∧ 3*polar v A=0 ∧ cube A-D^3*n=0) := by
    rintro ⟨f0,c0,l0,d0⟩
    have d1 : cube A=n*D^3 := (sub_eq_zero.mp d0).trans (mul_comm _ _)
    have l1 := (mul_eq_zero.mp l0).resolve_left (by decide)
    have c1 := (mul_eq_zero.mp c0).resolve_left (by decide)
    obtain ⟨j,x0⟩ := exists_coord v0
    have top : cube A ≠ 0 := by simpa [d1,eq_comm] using Rotor.nocube_scale nc dn 0
    have ne (r : ℤ) : cube A-r^3 ≠ 0 :=
      sub_ne_zero.mpr fun h => Rotor.nocube_scale nc dn r (h.symm.trans d1)
    have u : Block.coeff A j ≠ 0 := mul_ne_zero (mul_ne_zero top (ne _)) (ne _)
    have w : (↑(0:ℕ):ℤ) ∣ (1:ℤ)*Block.coeff A j*v j^5 :=
      Block.coordinate (by simp [l1]) (by simp [c1]) (by simp [f0]) j
    exact mul_ne_zero u (pow_ne_zero 5 x0) (by simpa using w)
  obtain ⟨r,q,nr,fr,fq,w⟩ := any_double (b.cube.mono (by omega : 3*h+2 ≤ 6*h+10))
    ((t3.mul (a.polar b)).mono (by omega)) ((t3.mul (b.polar a)).mono (by omega))
    ((a.cube.sub ((d.pow 3).mul k)).mono (by omega)) nz g s x y
  refine ⟨r • A+q • v,r*D,mul_ne_zero nr dn,(fr.mul d).mono (by omega),
    ((a.scale fr).add (b.scale fq)).mono (by omega),Near.of_dvd ?_⟩
  intro l
  have u := congrFun z l
  rw [show (r • A+q • v) l-((r*D) • U) l=(q-r*t)*v l by
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply] at u ⊢
    linear_combination r*u]
  exact dvd_mul_of_dvd_left w _

#print axioms line_any

end
end Local

end ThreeCubesResearch.QC
