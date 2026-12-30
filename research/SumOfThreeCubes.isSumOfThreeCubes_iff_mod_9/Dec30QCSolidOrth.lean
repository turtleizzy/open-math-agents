import Dec30QCSolidScaled

/-! The primitive recovery inverts the scalar orthogonality equation over the integers. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

variable {q a b c : Eis} {x y z e : ℤ}

theorem A_value (q : Eis) (iso : star a*a+star c*b+star b*c=0) :
    (ofColumn q a b c).A=(b*star c).re := by
  have g := congrArg re iso
  obtain ⟨_,_⟩ := a
  obtain ⟨_,_⟩ := b
  obtain ⟨_,_⟩ := c
  simp only [Key.A,Key.M,ofColumn,norm_formula,re_add,re_zero,star_mk,re_mul,im_mul] at g ⊢
  linear_combination -g

theorem orth (iso : star a*a+star c*b+star b*c=0)
    (ht : (ofColumn q a b c).T ≠ 0)
    (he : y+z=(ofColumn q a b c).T^2*e)
    (hs : let k := ofColumn q a b c
          (2*k.R-k.S)*y+(2*k.S-k.R)*z-3*k.A*x+
            k.T*e*(k.A^2-k.A*k.B+k.B^2)=0) :
    star a*((x:Eis)*a+star (beta y z)*c) +
    star c*(beta y z*a+W*x*b) + star b*((y+z:Eis)*b+star W*x*c) = 0 := by
  dsimp only at hs
  rw [A_value q iso] at hs
  have g := congrArg re iso
  obtain ⟨_,_⟩ := a
  obtain ⟨d,f⟩ := b
  obtain ⟨u,v⟩ := c
  apply QuadraticAlgebra.ext
  · apply mul_left_cancel₀ ht
    simp only [Key.T,Key.R,Key.S,ofColumn,norm_formula,W,beta,star_mk,re_add,im_add,
      re_zero,re_mul,im_mul,re_intCast,im_intCast,Int.cast_id] at g he hs ⊢
    linear_combination (u^2-u*v+v^2)*hs+x*(u^2-u*v+v^2)*g+(u^2-u*v+v^2)*(d^2-d*f+f^2)*he
  · simp only [W,beta,star_mk,re_add,im_add,im_zero,re_mul,im_mul,re_intCast,
      im_intCast,Int.cast_id]
    ring

#print axioms A_value
#print axioms orth

end Flag.Solid

end ThreeCubesResearch.QC
