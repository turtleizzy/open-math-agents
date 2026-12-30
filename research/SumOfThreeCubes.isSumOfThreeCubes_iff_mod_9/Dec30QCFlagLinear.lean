import Dec30QCFlagMatrix

/-! The single complex minor and the scalar orthogonality equation in integer coordinates. -/
namespace ThreeCubesResearch.QC

namespace Flag
open EisensteinResidual QuadraticAlgebra

open FX.Unitary

def ofColumn (q a b c : Eis) : Key :=
  ⟨q,a,c,(b*star c).re-(b*star c).im⟩

namespace Column
variable {q a b c : Eis} {x y z : ℤ}

theorem A_value (h : Column q a b c x y z) :
    (ofColumn q a b c).A=(b*star c).re := by
  have l := congrArg re h.iso
  obtain ⟨_,_⟩ := a
  obtain ⟨_,_⟩ := b
  obtain ⟨_,_⟩ := c
  simp only [Key.A,Key.M,ofColumn,norm_formula,re_add,re_zero,star_mk,re_mul,im_mul] at l ⊢
  linear_combination -l

theorem scalar (h : Column q a b c x y z) :
    let k := ofColumn q a b c
    k.T*((2*k.R-k.S)*y+(2*k.S-k.R)*z-3*k.A*x) +
      (y+z)*(k.A^2-k.A*k.B+k.B^2)=0 := by
  dsimp only
  rw [h.A_value]
  have l := congrArg re h.iso
  have p := congrArg re h.orth
  obtain ⟨_,_⟩ := a
  obtain ⟨_,_⟩ := b
  obtain ⟨u,v⟩ := c
  simp only [Key.T,Key.R,Key.S,ofColumn,norm_formula,W,beta,star_mk,re_add,im_add,
    re_zero,re_mul,im_mul,re_intCast,im_intCast,Int.cast_id] at l p ⊢
  linear_combination (u^2-u*v+v^2)*p - x*(u^2-u*v+v^2)*l

theorem marked_pair (h : Column q a b c x y z) :
    let k := ofColumn q a b c
    let L := k.T*x-k.A*(y+z)
    k.Y L (y+z)=k.T^2*y ∧ k.Z L (y+z)=k.T^2*z := by
  have g : c^2 * star (star (beta y z)*c^2+(1-star W)*x*a*c-(y+z:Eis)*a*b) =
      c^2 * star (q*star c) := by rw [h.wedge]
  rw [star_sub,star_add,star_mul,star_star,star_pow,star_mul,star_mul,star_mul,
    star_sub,star_one,star_star,star_intCast,star_mul,star_mul,star_add,star_intCast,
    star_intCast,star_mul,star_star] at g
  have h₁ := congrArg re g
  have h₂ := congrArg im g
  dsimp only
  unfold Key.Y Key.Z
  rw [h.A_value]
  obtain ⟨_,_⟩ := q
  obtain ⟨_,_⟩ := a
  obtain ⟨_,_⟩ := b
  obtain ⟨_,_⟩ := c
  simp only [Key.T,Key.R,Key.S,Key.U,Key.V,ofColumn,norm_formula,W,beta,star_mk,
    pow_succ,pow_zero,one_mul,re_add,im_add,re_sub,im_sub,re_one,im_one,
    re_mul,im_mul,re_intCast,im_intCast,Int.cast_id] at h₁ h₂ ⊢
  exact ⟨by linear_combination -h₁,by linear_combination -h₂⟩

end Column

#print axioms Column.scalar
#print axioms Column.marked_pair

end Flag

end ThreeCubesResearch.QC
