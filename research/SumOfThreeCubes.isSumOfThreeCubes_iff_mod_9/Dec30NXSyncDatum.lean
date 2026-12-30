import Dec30NXSolidIff

/-! The second norm can prescribe the chosen cube root modulo the base. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {B D z u v : ℤ}

theorem datum' (h : B≠0) (i : 3∣B) (q : (z*u)^3 ≡ D [ZMOD B^25])
    (g : IsCoprime u B) (t : z∣B^2) (w : IsCoprime v B) (s : Supported v D) (l : v≠0) :
    ∃ a : ℤ, IsCoprime a (B^10*v) ∧ a≠0 ∧
      (z*a)^3 ≡ D [ZMOD B^10*v] ∧ Supported a D ∧ z*u ≡ z*a [ZMOD B^10] := by
  obtain ⟨b,r,eb,cb,f,j⟩ := choose q g w s l
  have nz := ensure h i q g t
  have t3 : 3∣B^25*v := dvd_mul_of_dvd_left (dvd_pow i (by decide)) _
  obtain ⟨x,y,m⟩ := adjust (mul_ne_zero (pow_ne_zero 25 h) l) t3 nz
    (z^2*(2+b)) (z*(b-1)*r) ((b-1)*r^2)
  have e := (norm_residue f j).trans y
  let L := (3*z^2)^3
  have dl : L∣B^15 := by
    rw [show B^15=(B*(B^2)^2)^3 by ring]
    exact pow_dvd_pow_of_dvd (mul_dvd_mul i (pow_dvd_pow_of_dvd t _)) _
  have lj : L*(B^10*v)∣B^25*v := by
    rw [show B^25*v=B^15*(B^10*v) by ring]
    exact mul_dvd_mul dl (dvd_refl _)
  have nzL : L≠0 := ne_zero_of_dvd_ne_zero (pow_ne_zero 15 h) dl
  obtain ⟨d,a⟩ := (e.of_dvd (dl.trans ((pow_dvd_pow _ (by decide : 15≤25)).trans
    (dvd_mul_right _ _)))).dvd_iff.mp (show L∣(3*z^2)^3*b by exact dvd_mul_right _ _)
  change L*b ≡ x [ZMOD _] at e
  rw [a] at e
  have ed := cancel_dvd nzL e lj
  have dd := (eb.of_dvd (pow_dvd_pow _ (by decide : 10≤25))).trans (ed.of_mul_right _)
  have dz := t.trans (pow_dvd_pow _ (by decide : 2≤10))
  obtain ⟨A,p⟩ := (dd.of_dvd dz).dvd_iff.mp (dvd_mul_right _ _)
  rw [p] at dd ed a
  have np : z≠0 := ne_zero_of_dvd_ne_zero (pow_ne_zero 2 h) t
  have cp : IsCoprime A B := cop_transfer (cancel_dvd np dd
    (by
      rw [show B^10=B^9*B by ring]
      exact mul_dvd_mul (t.trans (pow_dvd_pow _ (by decide : 2≤9))) (dvd_refl _))) g
  have cv := (cop_transfer (ed.of_mul_left _) cb).of_mul_left_right
  have co := (cp.pow_right (n:=10)).mul_right cv
  refine ⟨A,co,fun z0 => nn i cp (by simp [z0]),(ed.pow 3).symm.trans
    (f.of_dvd (mul_dvd_mul (pow_dvd_pow _ (by decide : 10≤25)) (dvd_refl _))),?_,dd⟩
  intro p hp pv
  have k := Nat.prime_iff_prime_int.mp hp
  apply m p hp (by rw [a]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right pv _) _)
  intro r
  have np' := k.coprime_iff_not_dvd.mp (restrict co pv (dvd_refl _))
  rcases k.dvd_or_dvd r with y|y
  · exact np' (dvd_mul_of_dvd_left (dvd_pow (k.dvd_of_dvd_pow y) (by decide)) _)
  exact np' (dvd_mul_of_dvd_right y _)

#print axioms datum'

end Sync

end ThreeCubesResearch.NX
