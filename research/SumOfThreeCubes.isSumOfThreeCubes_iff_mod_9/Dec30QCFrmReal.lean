import Dec30QCFrmSplit

/-! For every point of the nodal branch the second factor can be taken real after rotation. -/
namespace ThreeCubesResearch.QC

namespace Frm

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox Piv

variable {n k c r y z s : ℤ} {d q : Eis} {A B : Vec ℤ} {E G H : Vec Eis}


variable {a : ℤ} {P D : Vec ℤ}

theorem norm_mix (hn : ¬∃ i : ℤ, i^3=n) (he : form 1 r y z=n)
    (f : Proj.Factor n c r y z A B) :
    N (n:Eis) (Proj.rotated n A B)=
      3*star W*c^2*((y+(z-r):ℤ):Eis)*beta r z := by
  have hc : c ≠ 0 := by have := f.hc.1; omega
  have t := congrArg (N (n:Eis)) f.rotated_eq
  have m : N (n:Eis) (plane (star W*r+y+z))=(star W*r+y+z)^3-(n:Eis) := by
    simp only [N,plane]
    ring
  rw [NormGrid.norm_mul,norm_turn,f.norm,Int.cast_mul,norm_sc,m,plane_cube he] at t
  apply mul_left_cancel₀ (mul_ne_zero (Int.cast_ne_zero.mpr hc : (c:Eis) ≠ 0)
    (Int.cast_ne_zero.mpr (nonzero hn he)))
  linear_combination t

theorem together (hn : ¬∃ i : ℤ, i^3=n) (he : form 1 r y z=n)
    (f : Proj.Factor n c r y z A B) (g : Proj.Factor n a (-r) y (z-r) P D) :
    ∃ E, Frame n c (a:Eis) r z A B E (conj (turn P)) := by
  have hc : c ≠ 0 := by have := f.hc.1; omega
  have ha : a ≠ 0 := by have := g.hc.1; omega
  obtain ⟨E,v⟩ := split hn he f g
  refine ⟨E,hc,Int.cast_ne_zero.mpr ha,f.eq,v,?_⟩
  have t := congrArg (N (n:Eis)) v
  rw [NormGrid.norm_mul,reverse_norm,g.norm,Int.cast_mul,norm_sc,norm_mix hn he f] at t
  apply mul_left_cancel₀ (mul_ne_zero (Int.cast_ne_zero.mpr ha : (a:Eis) ≠ 0)
    (Int.cast_ne_zero.mpr (nonzero hn ((mirror r y z).trans he))))
  unfold twist
  linear_combination t

theorem real (hn : ¬∃ i : ℤ, i^3=n) (he : form 1 r y z=n) :
    ∃ c a A B P E, (1 ≤ c ∧ c ≤ 6*|n|) ∧ (1 ≤ a ∧ a ≤ 6*|n|) ∧
      Frame n c (a:Eis) r z A B E (conj (turn P)) ∧
      N n A=c*(y+z) ∧ N n P=a*(y+(z-r)) ∧ aim n 1 (a:Eis) r (conj (turn P))=0 := by
  obtain ⟨c,A,B,h⟩ := Piv.left hn he
  obtain ⟨a,P,D,g⟩ := Piv.left hn ((mirror r y z).trans he)
  obtain ⟨E,f⟩ := together hn he h g
  refine ⟨c,a,A,B,P,E,h.hc,g.hc,f,h.norm,g.norm,?_⟩
  simp [aim,reverse_norm,im_mul]

#print axioms norm_mix
#print axioms together
#print axioms real

end Frm

end ThreeCubesResearch.QC
