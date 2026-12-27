import Dec27BinaryFrameLift

/-! Unit conditions for the two transverse families. -/
namespace ThreeCubesResearch.BinaryFamily.Rotate
open Lift

variable {R : Type*} [CommRing R] {n a b c d U z t₀ w v e : R}

def Ready (n U z : R) : Prop :=
  ∃ a b c d t, Frame n a b c d U z t ∧ IsUnit (k t) ∧ IsUnit (j a b c d) ∧
    IsUnit (value n a b c d U z t) ∧ IsSquare (3*value n a b c d U z t*U) ∧ U ∣ n-z^3

theorem unitProduct {x y t : R} (h : x*y=t) (ht : IsUnit t) : IsUnit y := by
  rw [← h] at ht
  exact (IsUnit.mul_iff.mp ht).2

theorem assemble (hn : IsNilpotent n) (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (hU : IsUnit U) (ht : lin a b U z t₀=0) (hs : IsUnit (slope a b U z))
    (hj : IsUnit (j a b c d)) (hm : IsUnit (mark a b U z t₀))
    (hc : IsUnit (cubic a b t₀)) (hk : IsUnit (k t₀))
    (he : IsUnit e) (hv : IsUnit v)
    (hsq : n ∣ 3*(-(a-t₀*b)*mark a b U z t₀)*U*e^2-v^2) :
    Ready n U z := by
  obtain ⟨r,t,f,hr,ht'⟩ := frameLift hn ht hs ((h3.mul hj).mul hm) (h2.mul hc)
  obtain ⟨u,hu⟩ := he.dvd (a:=v)
  have hu' : IsUnit u := unitProduct hu.symm hv
  have eq0 : reduce n (3*(-(a-t₀*b)*mark a b U z t₀)*U)=reduce n (u^2) := by
    rw [hu,mul_pow,mul_comm (e^2),←sub_mul] at hsq
    exact Ideal.Quotient.eq.mpr
      (Ideal.mem_span_singleton.mpr ((he.pow 2).dvd_mul_right.mp hsq))
  have eq : reduce n (3*value n a b (r*c) (r*d) U z t*U)=reduce n (u^2) := by
    rw [← eq0]
    simp only [value,mark,X,Y,map_mul,map_add,map_sub,map_pow,map_neg,ht',reduce_self,
      zero_mul,zero_sub,neg_mul]
  have hval := unit_of_eq hn eq (hu'.pow 2)
  refine ⟨a,b,r*c,r*d,t,f,unit_of_eq hn ?_ hk,?_,?_,lift_square hn h2 eq hu',hU.dvd⟩
  · simp [k,ht']
  · convert hr.mul hj using 1
    unfold j
    ring
  · exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hval).1).2

theorem residue_unit (hn : IsNilpotent n) (h3 : IsUnit (3:R)) (hU : IsUnit U)
    (hw : IsUnit w) (he : n ∣ U^3+4*z^3+3*U*w^2) : IsUnit (U^3+4*z^3) := by
  apply unit_of_eq hn _ ((h3.mul hU).mul (hw.pow 2)).neg
  rw [reduce,Ideal.Quotient.eq,Ideal.mem_span_singleton,sub_neg_eq_add]
  exact he

#print axioms assemble

end ThreeCubesResearch.BinaryFamily.Rotate
