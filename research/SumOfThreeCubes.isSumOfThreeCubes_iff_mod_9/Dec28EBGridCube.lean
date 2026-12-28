import Dec28EBGridScale

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

private theorem scalar_norm (w d a : R) (inv : w*d=1) :
    N (w^3) ⟨1+a,a*d,a*d^2⟩=1+3*a := by
  unfold N
  rw [show w^3*(a*d)^3=a^3*(w*d)^3 by ring,
      show (w^3)^2*(a*d^2)^3=a^3*(w*d)^6 by ring,
      show 3*w^3*(1+a)*(a*d)*(a*d^2)=3*(1+a)*a^2*(w*d)^3 by ring,inv]
  ring

theorem from_cube {w n : R} (e : w^3=n) (h : IsUnit w) (t : IsUnit (3:R)) :
    Full n 1 := by
  subst n
  obtain ⟨d,hd⟩ := h
  obtain ⟨b,hb⟩ := t
  have u : w*(↑d⁻¹:R)=1 := by rw [←hd]; exact d.mul_inv
  let a : E R := ⟨0,-(↑b⁻¹:R)⟩
  have j : put w*put (↑d⁻¹:R)=1 := by
    apply QuadraticAlgebra.ext <;> simp [put,u]
  have l : 1+3*a=(⟨1,-1⟩ : E R) := by
    rw [show (3:E R)=1+1+1 by ring]
    apply QuadraticAlgebra.ext <;> simp only [a,re_add,im_add,re_mul,im_mul,re_one,im_one]
    · ring
    have r : 3*(↑b⁻¹:R)=1 := by rw [←hb];exact b.mul_inv
    linear_combination -r
  have v := (scalar_norm _ _ a j).trans l
  rw [show put w^3=put (w^3) by
       apply QuadraticAlgebra.ext <;> simp only [put,pow_succ,pow_zero,one_mul,re_mul,im_mul] <;> ring] at v
  apply norm_lifts (z:=w) _ v
  · rw [show Q (1:R) (-1)=3 by unfold Q;ring]
    exact ⟨b,hb⟩
  ring

#print axioms from_cube

end ThreeCubesResearch.FixedGrid
