import Dec30QCFlagTest

/-! Real and imaginary divisibility and absence of nonzero square-zero classes off three. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

theorem prime {p : ℕ} (hp : p.Prime) : Prime (p:ℤ) := by
  refine ⟨Int.natCast_ne_zero.mpr hp.ne_zero,?_,?_⟩
  · intro hu
    exact hp.not_dvd_one (by simpa using Int.natCast_dvd.mp (show (p:ℤ) ∣ 1 from hu.dvd))
  · intro a b h
    rw [Int.natCast_dvd,Int.natAbs_mul] at h
    simpa only [Int.natCast_dvd] using hp.dvd_mul.mp h

theorem away {p : ℕ} (hp : p.Prime) (hn : p ≠ 3) : ¬(p:ℤ) ∣ 3 := by
  intro h
  exact hn ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
    (Int.natCast_dvd.mp h))

theorem components {z : Eis} {m : ℤ} : (m:Eis) ∣ z ↔ m ∣ z.re ∧ m ∣ z.im := by
  constructor
  · rintro ⟨u,rfl⟩
    simp [re_mul,im_mul]
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨⟨a,b⟩,by apply QuadraticAlgebra.ext <;> simp [ha,hb]⟩

theorem cast_norm {z : Eis} {m : ℤ} (h : (m:Eis) ∣ z) : m^2 ∣ z.norm := by
  obtain ⟨u,rfl⟩ := h
  rw [map_mul,norm_intCast,Int.cast_id]
  exact dvd_mul_right _ _

theorem cancel_int {z : Eis} {p a : ℤ} (hp : Prime p) (ha : ¬p ∣ a)
    (h : (p:Eis) ∣ (a:Eis)*z) : (p:Eis) ∣ z := by
  rw [components] at h ⊢
  simp [re_mul,im_mul] at h
  exact ⟨(hp.dvd_mul.mp h.1).resolve_left ha,(hp.dvd_mul.mp h.2).resolve_left ha⟩

theorem cancel_eis {x y : Eis} {p : ℤ} (hp : Prime p) (hx : ¬p ∣ x.norm)
    (h : (p:Eis) ∣ x*y) : (p:Eis) ∣ y := by
  apply cancel_int hp hx
  rw [NormGrid.norm_eis,mul_comm x,_root_.mul_assoc]
  exact dvd_mul_of_dvd_right h _

theorem reduced {z : Eis} {p : ℤ} (hp : Prime p) (ha : ¬p ∣ 3)
    (h : (p:Eis) ∣ z^2) : (p:Eis) ∣ z := by
  rw [components] at h ⊢
  rw [sq,re_mul,im_mul] at h
  have hz : p ∣ 3*z.im^3 := by
    rw [show 3*z.im^3=(2*z.re+z.im)*(z.re*z.im+z.im*z.re+(-1)*z.im*z.im)-
      (4*z.im)*(z.re*z.re+(-1)*z.im*z.im) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h.2 _) (dvd_mul_of_dvd_right h.1 _)
  have hu := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hz).resolve_left ha)
  refine ⟨hp.dvd_of_dvd_pow (n:=2) ?_,hu⟩
  convert dvd_add h.1 (dvd_mul_of_dvd_left hu z.im) using 1
  ring

#print axioms prime
#print axioms cancel_eis
#print axioms reduced

end Flag.Solid

end ThreeCubesResearch.QC
