import Dec28EBGridSound

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

theorem factor_sc (n d : R) (B : Vec (E R)) :
    factor n (sc (put d) B)=sc (d^2) (factor n B) := by
  apply Vec.ext <;>
    simp only [factor,norm_eq,pol,sc,put,re_mul,im_mul] <;> ring

theorem mul_scaled (n r s : R) (U V : Vec R) :
    mul n (sc r U) (sc s V)=sc (r*s) (mul n U V) := by
  apply Vec.ext <;> simp only [mul,sc] <;> ring

theorem double_sc (r s : R) (U : Vec R) : sc r (sc s U)=sc (r*s) U := by
  apply Vec.ext <;> simp only [sc,mul_assoc]

variable {n m x y z : R} {A : Vec R} {B : Vec (E R)}

theorem Lift.scale (h : Lift n m A B x y z) (d : R) :
    Lift n (d^3*m) (sc d A) (sc (put d) B) x y z := by
  constructor
  · rw [factor_sc,mul_scaled,h.row,double_sc,show d*d^2=d^3 by ring]
  · rw [norm_sc,h.col]
    apply QuadraticAlgebra.ext <;> simp only [put,pow_succ,pow_zero,one_mul,re_mul,im_mul] <;> ring
  rw [norm_sc,h.balance,mul_assoc]

theorem Full.scale (h : Full n m) (d : R) : Full n (d^3*m) := by
  obtain ⟨a,b,x,y,z,g,e⟩ := h
  exact ⟨_,_,_,_,_,g.scale d,e⟩

theorem Full.times27 (h : Full n 1) : Full n 27 := by
  rw [show (27:R)=3^3*1 by ring]
  exact h.scale 3

theorem constant {n x z : R} (e : x^3+z^3=n) (s : x=1 ∨ x= -1) : Full n 1 := by
  have w : N (put n) (⟨put x,0,0⟩ : Vec (E R))=⟨x,0⟩ := by
    apply QuadraticAlgebra.ext <;> simp only [N,put,pow_succ,pow_zero,one_mul,re_mul,im_mul,
      re_add,im_add,re_sub,im_sub,re_zero,im_zero] <;> rcases s with rfl|rfl <;> ring
  refine norm_lifts (z:=z) ?_ w ?_
  · linear_combination e
  rcases s with rfl|rfl <;> simp [Q]

#print axioms Lift.scale
#print axioms constant

end ThreeCubesResearch.FixedGrid
