import Dec30QCFrmReal
import Dec30QCFrmEncode

/-! An exact test for reusing both real factors when changing the deformation. -/
namespace ThreeCubesResearch.QC

namespace Frm

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox Piv

variable {n k c r y z s : ℤ} {d q : Eis} {A B : Vec ℤ} {E G H : Vec Eis}


def Entry (n k c r z : ℤ) (A B : Vec ℤ) : Prop :=
  ∃ d E G, Offer n c d ∧ Frame n c d r z A B E G ∧ aim n k d r G=0

theorem at_factor (hn : ¬∃ i : ℤ, i^3=n) (hr : r ≠ 0) (f : Proj.Factor n c r y z A B) :
    Entry n k c r z A B ↔ form k r y z=n := by
  have hc : c ≠ 0 := by have := f.hc.1; omega
  constructor
  · rintro ⟨d,E,G,_,p,a⟩
    obtain ⟨y',h,u⟩ := p.decode hr a
    have h' := mul_left_cancel₀ hc (h.symm.trans f.norm)
    rwa [add_right_cancel h'] at u
  intro he
  have hs : y+z ≠ 0 := by
    intro v
    rw [show y= -z by omega] at he
    exact hn ⟨r,by unfold form at he; linear_combination he⟩
  obtain ⟨q,E,b,e,a⟩ := Piv.right hn hr he
  obtain ⟨H,h⟩ := Piv.combine hr hs he f e a
  have p := promote hc b.1 h
  have v := p.scalar k
  rw [f.norm,error_eq,he,sub_self,mul_zero,mul_zero] at v
  refine ⟨twist c q,_,_,Or.inr ⟨q,b.1,b.2,rfl⟩,p,?_⟩
  exact (mul_eq_zero.mp v).resolve_left (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hc)) (mul_ne_zero hc hs))
    (EisensteinResidual.norm_pos (beta_ne hr z)).ne')

theorem joint_eq (r y z u : ℤ) :
    form 0 r y z-form 1 r u (y+z-u)=
      3*(y+z)*((r-(y+z))*(r+u)+(y^2+y*z+z^2)) := by
  simp only [form,norm_formula,beta]
  ring

theorem joint (hn : ¬∃ i : ℤ, i^3=n) (h : form 0 r y z=n) :
    (∃ u, form 1 r u (y+z-u)=n) ↔ r-(y+z) ∣ y^2+y*z+z^2 := by
  have hs : y+z ≠ 0 := by
    intro v
    rw [show y= -z by omega] at h
    exact hn ⟨r,by unfold form at h; linear_combination h⟩
  constructor
  · rintro ⟨u,e⟩
    refine ⟨-(r+u),mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℤ) ≠ 0) hs) ?_⟩
    linear_combination h-e-joint_eq r y z u
  rintro ⟨v,e⟩
  refine ⟨-v-r,?_⟩
  linear_combination h-joint_eq r y z (-v-r)-3*(y+z)*e

theorem same_factors (hn : ¬∃ i : ℤ, i^3=n) (hr : r ≠ 0) (f : Proj.Factor n c r y z A B)
    (h : Entry n 0 c r z A B) :
    (∃ w, Entry n 1 c r w A B) ↔ r-(y+z) ∣ y^2+y*z+z^2 := by
  have eq := (at_factor hn hr f).mp h
  rw [←joint hn eq]
  have g (u : ℤ) : Proj.Factor n c r u (y+z-u) A B := by
    refine ⟨f.hc,?_,?_,f.eq⟩
    · rw [show u+(y+z-u)=y+z by ring,f.norm]
    · rw [show u+(y+z-u)=y+z by ring]
      exact f.eval
  constructor
  · rintro ⟨w,p⟩
    refine ⟨y+z-w,(at_factor hn hr (g _)).mp ?_⟩
    rwa [show y+z-(y+z-w)=w by ring]
  rintro ⟨u,hu⟩
  exact ⟨_,(at_factor hn hr (g u)).mpr hu⟩

#print axioms at_factor
#print axioms joint
#print axioms same_factors

end Frm

end ThreeCubesResearch.QC
