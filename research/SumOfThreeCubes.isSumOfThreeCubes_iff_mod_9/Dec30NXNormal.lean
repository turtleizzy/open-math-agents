import Dec30NXArea

/-! An integral normal to the plane containing the cubic traces. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 2000000

def normal (v : Vec Eis) : Vec ℤ :=
  ⟨3*(v.r.norm+kappa v),
   v.s.norm+trE (v.r*star v.t),
   v.s.norm+trE (W*v.r*star v.t)⟩

def liftInts (u : Vec ℤ) : Vec Eis := ⟨u.r,u.s,u.t⟩

def dot {R : Type*} [CommRing R] (u v : Vec R) : R :=
  u.r*v.r+u.s*v.s+u.t*v.t

theorem normal_cast (v : Vec Eis) :
    liftInts (normal v) =
      levelPlane W (star W) v.r v.s v.t (star v.r) (star v.s) (star v.t) := by
  have h (u z : Eis) : (1-W)*u*star z+(1-star W)*star u*z =
       ((3*(u*star z).re : ℤ):Eis) := by
    apply QuadraticAlgebra.ext <;>
      simp [W,re_mul,im_mul,re_star,im_star] <;> ring
  apply Vec.ext <;> simp only [liftInts,normal,kappa,levelPlane,h,trE_cast,
    Int.cast_mul,Int.cast_ofNat,Int.cast_add,norm_eis,star_mul,star_star] <;> ring

theorem outputs_cast (v : Vec Eis) (p : Eis) :
    liftInts (triples v p) =
      outputs W (star W) v.r v.s v.t (star v.r) (star v.s) (star v.t) p (star p) := by
  apply Vec.ext <;> simp only [liftInts,cast_rx,cast_ry,cast_rz,outputs]

theorem area_int {v : Vec Eis} (u : zeroLine v) :
    cross (triples v 1) (triples v W) = sc (-denominator v) (normal v) := by
  have h := area Wtrace Wnorm u
  have e : (denominator v:Eis) = modulus v := (modulus_formula v).symm
  have g := outputs_cast v 1
  rw [star_one] at g
  rw [←normal_cast,←outputs_cast v W,←g] at h
  change _ = sc (-modulus v) _ at h
  rw [←e] at h
  apply Vec.ext <;> apply Int.cast_injective (α:=Eis) <;>
    simp only [cross,Int.cast_sub,Int.cast_mul,sc,Int.cast_neg]
  · exact congrArg Vec.r h
  · exact congrArg Vec.s h
  · exact congrArg Vec.t h

#print axioms normal_cast
#print axioms outputs_cast
#print axioms area_int

end ThreeCubesResearch.NX
