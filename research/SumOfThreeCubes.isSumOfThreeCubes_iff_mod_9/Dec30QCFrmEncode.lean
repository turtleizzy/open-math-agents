import Dec30QCFrmScalar

/-! The normalized frame still covers every ordinary deformed representation. -/
namespace ThreeCubesResearch.QC

namespace Frm

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox Piv

variable {n k c r y z s : ℤ} {d q : Eis} {A B : Vec ℤ} {E G H : Vec Eis}


def step (c : ℤ) (q : Eis) := 3*star W*c^2*q

theorem promote (hc : c ≠ 0) (hq : q ≠ 0) (h : Factors n c q r z A B E H) :
    Frame n c (twist c q) r z A B (sc (step c q) E) (sc (star W) H) := by
  refine ⟨hc,twist_ne hc hq,h.base,?_,?_⟩
  · rw [mul_sc,sc_mul,h.mix,sc_sc,sc_sc]
    congr 1
    unfold step twist
    linear_combination 3*star W*c^2*q^2*Wnorm
  · rw [norm_sc,h.col]
    unfold step twist
    ring

def Offer (n c : ℤ) (d : Eis) : Prop :=
  (∃ a : ℤ, 1 ≤ a ∧ a ≤ 6*|n| ∧ d=(a:Eis)) ∨
    ∃ q : Eis, q ≠ 0 ∧ q.norm ≤ twistBound n ∧ d=twist c q

theorem lift (hn : ¬∃ i : ℤ, i^3=n) (hr : r ≠ 0) (he : form k r y z=n) :
    ∃ c d A B E G, 1 ≤ c ∧ c ≤ 6*|n| ∧ Offer n c d ∧ Frame n c d r z A B E G ∧
      N n A=c*(y+z) ∧ aim n k d r G=0 := by
  obtain ⟨c,q,A,B,E,H,h,t⟩ := Piv.encode hn hr he
  have hc : c ≠ 0 := by have := h.first.1; omega
  have p := promote hc h.second.1 h.toFactors
  have hs : y+z ≠ 0 := by
    intro v
    rw [show y= -z by omega] at he
    exact hn ⟨r,by unfold form at he; linear_combination he⟩
  have a : N n A ≠ 0 := by rw [t]; exact mul_ne_zero hc hs
  refine ⟨c,twist c q,_,_,_,_,h.first.1,h.first.2,
    Or.inr ⟨q,h.second.1,h.second.2,rfl⟩,p,t,?_⟩
  have v := p.scalar k
  have e : error n k c r z (N n A)=0 := by rw [t,error_eq,he,sub_self,mul_zero]
  rw [e,mul_zero] at v
  exact (mul_eq_zero.mp v).resolve_left (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hc)) a)
    (EisensteinResidual.norm_pos (beta_ne hr z)).ne')

#print axioms promote
#print axioms lift

end Frm

end ThreeCubesResearch.QC
