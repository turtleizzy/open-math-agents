import Dec30NXSyncRefine

/-! Gluing two local choices of the cube root with controlled divisibility. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {B m x y z : ℤ}

def Part (B x : ℤ) : Prop := ∃ d u : ℤ, x=d*u ∧ d∣B^2 ∧ IsCoprime u B

theorem merge_part (hb : B≠0) (hm : m≠0) (c : IsCoprime B m) (a : Part B x) (b : Part m y)
    (i : x ≡ z [ZMOD B^25]) (j : y ≡ z [ZMOD m^25]) :
    Part (B*m) z := by
  obtain ⟨r,u,rfl,t,l⟩ := a
  obtain ⟨s,v,rfl,w,f⟩ := b
  have d := (restrict c.pow t w)
  have g := t.trans (pow_dvd_pow _ (by decide : 2≤25))
  have h := w.trans (pow_dvd_pow _ (by decide : 2≤25))
  obtain ⟨q,e⟩ := d.mul_dvd ((i.of_dvd g).dvd_iff.mp (dvd_mul_right _ _))
    ((j.of_dvd h).dvd_iff.mp (dvd_mul_right _ _))
  refine ⟨r*s,q,e,by rw [mul_pow]; exact mul_dvd_mul t w,?_⟩
  have nr := ne_zero_of_dvd_ne_zero (pow_ne_zero _ hb) t
  have ns := ne_zero_of_dvd_ne_zero (pow_ne_zero _ hm) w
  rw [e,mul_assoc] at i
  rw [e,mul_comm r s,mul_assoc] at j
  have au : u ≡ s*q [ZMOD B] := cancel_dvd nr i (by
    rw [show B^25=B^24*B by ring]
    exact mul_dvd_mul (t.trans (pow_dvd_pow _ (by decide))) (dvd_refl _))
  have av : v ≡ r*q [ZMOD m] := cancel_dvd ns j (by
    rw [show m^25=m^24*m by ring]
    exact mul_dvd_mul (w.trans (pow_dvd_pow _ (by decide))) (dvd_refl _))
  exact (cop_transfer au l).of_mul_left_right.mul_right (cop_transfer av f).of_mul_left_right

#print axioms merge_part

end Sync

end ThreeCubesResearch.NX
