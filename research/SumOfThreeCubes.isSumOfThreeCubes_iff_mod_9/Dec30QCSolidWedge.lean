import Dec30QCSolidOrth

/-! The two factors of the last column norm are cleared in the middle minor. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

variable {q a b c : Eis} {L e : ℤ}

set_option maxHeartbeats 650000 in
theorem wedge (iso : star a*a+star c*b+star b*c=0) (hc : c ≠ 0) (L e : ℤ) (q : Eis) :
    let k := ofColumn q a b c
    star (beta (k.Y L e) (k.Z L e))*c^2+(1-star W)*(Xnum k L e:Eis)*a*c-
      ((k.T^2*e:ℤ):Eis)*a*b=((k.T^2:ℤ):Eis)*q*star c := by
  dsimp only
  apply star_injective
  apply mul_left_cancel₀ (pow_ne_zero 2 hc)
  rw [star_sub,star_add,star_mul,star_star,star_pow,star_mul,star_mul,star_mul,
    star_sub,star_one,star_star,star_intCast,star_mul,star_mul,star_intCast,
    star_mul,star_star,star_mul,star_intCast]
  unfold Key.Y Key.Z Xnum
  rw [A_value q iso]
  obtain ⟨_,_⟩ := q
  obtain ⟨_,_⟩ := a
  obtain ⟨_,_⟩ := b
  obtain ⟨_,_⟩ := c
  apply QuadraticAlgebra.ext <;>
    simp only [Key.T,Key.R,Key.S,Key.U,Key.V,ofColumn,norm_formula,W,beta,star_mk,
      pow_succ,pow_zero,one_mul,re_add,im_add,re_sub,im_sub,re_one,im_one,
      re_mul,im_mul,re_intCast,im_intCast,Int.cast_id] <;> ring

theorem scaled (iso : star a*a+star c*b+star b*c=0) (hc : c ≠ 0)
    (ht : (ofColumn q a b c).T ≠ 0)
    (h : let k := ofColumn q a b c
         3*k.B*L= -k.H)
    (hp : let k := ofColumn q a b c
          k.P*e=k.U+k.V-3*k.S*L) :
    let k := ofColumn q a b c
    Column (((k.T^2:ℤ):Eis)*q) a b c (Xnum k L e) (k.Y L e) (k.Z L e) := by
  let k := ofColumn q a b c
  have hs := sum_pair k hp
  refine ⟨iso,orth iso ht hs (scalar k h e),?_⟩
  rw [←Int.cast_add,hs]
  exact wedge iso hc L e q

#print axioms wedge
#print axioms scaled

end Flag.Solid

end ThreeCubesResearch.QC
