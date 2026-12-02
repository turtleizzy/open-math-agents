import FixedSourceExceptionalSelfImage
import FixedSourceExceptionalGoodReduction

/-! A good reduction where the trigonal discriminant of the fixed-source
self-image quartic has ten simple roots. -/
namespace ThreeCubesResearch.FixedSourceExceptionalSelfGood
open FixedSourceExceptionalSelfImage CubicGapExceptionalContraction Polynomial
variable {K : Type*} [CommRing K]

def discriminant (a b c d k u : K) :=
  let f := a*k+c; let h := b*k+d; let delta := h^2-k*f^2
  let s := CubicGapExceptionalContraction.slope a b c d k u 1
  let t := CubicGapExceptionalContraction.slope a b c d k (bx f h k u 1) (byy f h k u 1)
  (-27:K)*delta^2*s*(4*delta*(g f h k u 1)^3+s*(u^2-k)^2*t^2)

theorem smooth11 :
    let D := discriminant (2:Polynomial (ZMod 11)) 9 0 10 5 X
    D=5*X^10+X^9-2*X^8+4*X^7-X^6-5*X^5-5*X^4+X^3-2*X^2+3*X+2 ∧ (4*X^8+X^7-5*X^6+2*X^5-5*X^4-4*X^3+4*X^2-3*X-4)*D+(4*X^9-2*X^8-3*X^7+3*X^6+3*X^5-2*X^4+4*X^3-3*X^2-X+3)*D.derivative=1 := by
  dsimp only
  have ch : (11:Polynomial (ZMod 11))=0 := CharP.cast_eq_zero _ 11
  have h : discriminant (2:Polynomial (ZMod 11)) 9 0 10 5 X=5*X^10+X^9-2*X^8+4*X^7-X^6-5*X^5-5*X^4+X^3-2*X^2+3*X+2 := by
    dsimp only [discriminant,CubicGapExceptionalContraction.slope,g,bx,byy,one_pow]
    linear_combination (-36431480454545455*X^10-325817621590909091*X^9-4294172967443181818*X^8-30530895158863636364*X^7-86448663721534090909*X^6-204811409953764204545*X^5-304681186359428267045*X^4-383137931729403409091*X^3-321224514476740056818*X^2-200885166770241477273*X-54258067565252130682)*ch
  rw [h]
  refine ⟨rfl,?_⟩
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_X,derivative_ofNat,derivative_neg,
    zero_mul,zero_add,mul_one,map_natCast,map_ofNat]
  linear_combination (20*X^18-5*X^17-24*X^16+26*X^15+12*X^14-33*X^13+20*X^12+10*X^11-26*X^10+21*X^9-15*X^7+7*X^6+12*X^5-9*X^4-3*X^3+X^2-3*X)*ch

#print axioms smooth11
end ThreeCubesResearch.FixedSourceExceptionalSelfGood
