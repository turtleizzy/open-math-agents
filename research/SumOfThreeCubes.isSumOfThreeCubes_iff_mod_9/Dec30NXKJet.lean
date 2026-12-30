import Dec30NXKReduce

/-! If a parameter root forces one more factor, the cube on the left would have a repeated root despite its inner derivative being one. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Klein

theorem jet (p q h : F[X]) (w : F)
    (e : (X+p^3)^3=q^3*h) (z : q.eval w=0) (u : h.eval w=0) : False := by
  have ds : X-C w ∣ X+p^3 := by
    rw [Polynomial.dvd_iff_isRoot,IsRoot]
    apply eq_zero_of_pow_eq_zero (n:=3)
    rw [←eval_pow,e,eval_mul,u,mul_zero]
  obtain ⟨s,hs⟩ := ds
  obtain ⟨g,hg⟩ := (Polynomial.dvd_iff_isRoot (p:=q) (a:=w)).mpr z
  have r : s^3=g^3*h := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (X_sub_C_ne_zero w))
    rw [hs,hg,mul_pow,mul_pow] at e
    linear_combination e
  have sv : s.eval w=0 := by
    apply eq_zero_of_pow_eq_zero (n:=3)
    rw [←eval_pow,r,eval_mul,u,mul_zero]
  have t := congrArg derivative hs
  rw [map_add,derivative_X,derivative_pow,derivative_mul,derivative_X_sub_C] at t
  have tn : derivative (p^3)=0 := by
    rw [derivative_pow,show ((3:ℕ):F)=0 by decide,map_zero,zero_mul,zero_mul]
  rw [←derivative_pow,tn,add_zero] at t
  have j := congrArg (fun P : F[X] => P.eval w) t
  simp [sv] at j

theorem obstruct (p q i j k : F[X]) (w : F)
    (e : X^3=divided p q i j k) (z : q.eval w=0)
    (u : (i+j+k).eval w=0) : False := by
  rw [residue p q i j k zeroF] at e
  refine jet p q (rest p q i j k) w ?_ z ?_
  · linear_combination e+X*p^3*(X+p^3)*zeroF
  unfold rest
  rw [eval_add,eval_add,eval_mul,eval_mul,eval_mul,u]
  simp [z]

#print axioms jet
#print axioms obstruct
end Klein

end ThreeCubesResearch.NX
