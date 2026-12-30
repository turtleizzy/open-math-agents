import Dec30QCFrmJoint
import PrimeDirectionPairContent

/-! An inert prime obstructs common real factors on a primitive solution. -/
namespace ThreeCubesResearch.QC

namespace Frm

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox Piv

variable {n k c r y z s : ℤ} {d q : Eis} {A B : Vec ℤ} {E G H : Vec Eis}


theorem inert {p : ℕ} (hp : p.Prime) (hi : p%3=2) (h : form 0 r y z=n)
    (hd : r-(y+z) ∣ y^2+y*z+z^2) (hv : (p:ℤ) ∣ r-(y+z)) :
    (p:ℤ) ∣ r ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z ∧ (p:ℤ)^3 ∣ n := by
  have m := hv.trans hd
  have part (x b : ℤ) (e : (p:ℤ) ∣ x^2+x*b+b^2) : (p:ℤ) ∣ b := by
    have t := PrimeDirectionPairContent.inert_norm hp hi (-x) b 1 (by
      rw [pow_one,show InertResidualFactors.Q (-x) b=x^2+x*b+b^2 by
        unfold InertResidualFactors.Q; ring]
      exact e)
    rw [pow_one] at t
    exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow t
  have u := part y z m
  have v := part z y (by rw [show z^2+z*y+y^2=y^2+y*z+z^2 by ring]; exact m)
  have a : (p:ℤ) ∣ r := by simpa using dvd_add hv (dvd_add v u)
  refine ⟨a,v,u,?_⟩
  simp only [form,mul_zero,zero_mul,sub_zero] at h
  rw [←h]
  exact dvd_add (dvd_add (pow_dvd_pow_of_dvd a _) (pow_dvd_pow_of_dvd v _))
    (pow_dvd_pow_of_dvd u _)

theorem dyadic (h : form 0 r y z=n) (hd : r-(y+z) ∣ y^2+y*z+z^2)
    (he : 2 ∣ n) : 8 ∣ n := by
  have parity (t : ℤ) : 2 ∣ t^3-t := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (t^3-t) 2).mp
    push_cast
    exact (by decide : ∀ x : ZMod 2, x^3-x=0) _
  have u := dvd_add (dvd_add (parity r) (parity y)) (parity z)
  have e := h
  simp only [form,mul_zero,zero_mul,sub_zero] at e
  have p : 2 ∣ r-(y+z) := by omega
  exact (inert (p:=2) (by decide) (by decide) h hd p).2.2.2

theorem move_required (hn : ¬∃ i : ℤ, i^3=n) (hr : r ≠ 0)
    (he : 2 ∣ n) (hn₈ : ¬8 ∣ n) (f : Proj.Factor n c r y z A B)
    (h : Entry n 0 c r z A B) : ¬∃ w, Entry n 1 c r w A B := by
  intro g
  exact hn₈ (dyadic ((at_factor hn hr f).mp h) ((same_factors hn hr f h).mp g) he)

theorem incompatible (hn : ¬∃ i : ℤ, i^3=n) (hr : r ≠ 0) (he : 2 ∣ n)
    (hn₈ : ¬8 ∣ n) {a w : ℤ} {P D : Vec ℤ} {J T : Vec Eis}
    (h₀ : Frame n c d r z A B E G) (v₀ : aim n 0 d r G=0)
    (h₁ : Frame n a q r w P D J T) (v₁ : aim n 1 q r T=0) :
    a*N n A ≠ c*N n P := by
  intro b
  obtain ⟨y,e,h⟩ := h₀.decode hr v₀
  obtain ⟨u,f,g⟩ := h₁.decode hr v₁
  have m : y+z=u+w := by
    rw [e,f] at b
    apply mul_left_cancel₀ (mul_ne_zero h₁.hc h₀.hc)
    linear_combination b
  have s : ∃ v, form 1 r v (y+z-v)=n := ⟨u,by rwa [show y+z-u=w by omega]⟩
  exact hn₈ (dyadic h ((joint hn h).mp s) he)

#print axioms incompatible

#print axioms inert
#print axioms dyadic
#print axioms move_required

end Frm

end ThreeCubesResearch.QC
