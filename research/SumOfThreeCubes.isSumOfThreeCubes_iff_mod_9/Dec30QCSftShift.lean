import Dec30QCFrmFinal

/-! The real factor stays fixed along an entire integral line. -/
namespace ThreeCubesResearch.QC

namespace Sft

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox Piv ThreeCubesResearch.QC.Frm

variable {n c x y z s t k : ℤ} {A B : Vec ℤ}

def along (n : ℤ) (A B : Vec ℤ) (h : ℤ) := delta B (sc h (adj n A))

theorem move (f : Proj.Factor n c x y z A B) (h u : ℤ) :
    Proj.Factor n c (x+h*(y+z)) u (y+z-u) A (along n A B h) := by
  have e : u+(y+z-u)=y+z := by ring
  refine ⟨f.hc,by rw [e,f.norm],?_,?_⟩
  · rw [e]
    obtain ⟨w,hb⟩ := f.eval
    refine ⟨w+h*(A.s+A.t*(2*x+h*(y+z))),?_⟩
    unfold ev at *
    linear_combination hb
  rw [along,mul_delta,sc_mul,mul_adj',f.eq,f.norm]
  apply Vec.ext <;> simp only [sc,scalar,delta,thetaSub] <;> ring

theorem shifted_eq (x y z u : ℤ) :
    form 0 x y z-form 1 (x+3*(y+z)) u (y+z-u)=
      3*(y+z)*((x+2*(y+z))*(u-x-(y+z))-(x+y)*(x+z)) := by
  simp only [form,norm_formula,beta]
  ring

theorem shifted (hn : ¬∃ i : ℤ, i^3=n) (h : form 0 x y z=n) :
    (∃ u, form 1 (x+3*(y+z)) u (y+z-u)=n) ↔ x+2*(y+z) ∣ (x+y)*(x+z) := by
  have hs : y+z ≠ 0 := by
    intro v
    rw [show y= -z by omega] at h
    exact hn ⟨x,by unfold form at h; linear_combination h⟩
  constructor
  · rintro ⟨u,e⟩
    refine ⟨u-x-(y+z),mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℤ) ≠ 0) hs) ?_⟩
    linear_combination shifted_eq x y z u-h+e
  rintro ⟨v,e⟩
  refine ⟨v+x+(y+z),?_⟩
  linear_combination h-shifted_eq x y z (v+x+(y+z))+3*(y+z)*e

theorem transfer (hn : ¬∃ i : ℤ, i^3=n) (hx : x ≠ 0) (hr : x+3*(y+z) ≠ 0)
    (f : Proj.Factor n c x y z A B) (h : Entry n 0 c x z A B) :
    (∃ w, Entry n 1 c (x+3*(y+z)) w A (along n A B 3)) ↔
      x+2*(y+z) ∣ (x+y)*(x+z) := by
  rw [←shifted hn ((at_factor hn hx f).mp h)]
  constructor
  · rintro ⟨w,p⟩
    refine ⟨y+z-w,(at_factor hn hr (move f 3 _)).mp ?_⟩
    rwa [show y+z-(y+z-w)=w by ring]
  rintro ⟨u,hu⟩
  exact ⟨_,(at_factor hn hr (move f 3 u)).mpr hu⟩

#print axioms move
#print axioms shifted_eq
#print axioms shifted
#print axioms transfer

end Sft

end ThreeCubesResearch.QC
