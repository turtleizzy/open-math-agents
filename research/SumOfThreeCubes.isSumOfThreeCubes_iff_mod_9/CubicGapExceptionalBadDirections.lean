import CubicGapExceptionalContraction
import CubicGapBoundaryBasis

/-! The exceptional condition places only algebraically many shift slopes
above a fixed pair of algebraic endpoint directions. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalBadDirections
open CubicGapExceptionalContraction Polynomial

theorem scale {K : Type*} [CommRing K] (a b c d k m x y s t : K) :
    exceptional a b c d k (m*x) (m*y) (m*s) (m*t)=m^3*exceptional a b c d k x y s t := by
  unfold exceptional level polar; ring

theorem relative_scale {L K : Type*} [Field L] [Field K] [Algebra L K]
    (a b c d k x y s t : L)
    (non : 3*k*cubic a b c d x y-level a b c d k x y≠0) (p q : K) (pn : p≠0)
    (h : let ι := algebraMap L K
      exceptional (ι a) (ι b) (ι c) (ι d) (ι k)
       (p*ι x+q*ι s) (p*ι y+q*ι t) (p*ι x-q*ι s) (p*ι y-q*ι t)=0) :
    IsAlgebraic L (q/p) := by
  let P : L[X] := exceptional (C a) (C b) (C c) (C d) (C k)
    (C x+X*C s) (C y+X*C t) (C x-X*C s) (C y-X*C t)
  have nP : P≠0 := by
    intro z
    have eqn := congrArg (eval 0) z
    simp [P,exceptional,level,polar] at eqn
    apply non
    dsimp [cubic,level,polar]; linear_combination eqn
  refine ⟨P,nP,?_⟩
  let f := algebraMap L K
  have reduced : exceptional (f a) (f b) (f c) (f d) (f k)
      (f x+q/p*f s) (f y+q/p*f t) (f x-q/p*f s) (f y-q/p*f t)=0 := by
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 3 pn)
    rw [←scale]
    have plus (u v : L) : p*(f u+q/p*f v)=p*f u+q*f v := by field_simp
    have minus (u v : L) : p*(f u-q/p*f v)=p*f u-q*f v := by field_simp
    simpa only [plus,minus] using h
  simpa [P,exceptional,level,polar,f,map_ofNat,mul_comm (q/p)] using reduced

/-- This applies in the ambient characteristic-zero field to the actual
projective direction of the shift. -/
theorem slope_algebraic {K : Type*} [Field K] [CharZero K]
    (a b c d k : ℤ) (x y s t : algebraicClosure ℚ K)
    (non : 3*(k:algebraicClosure ℚ K)*cubic (a:algebraicClosure ℚ K) b c d x y-
      level (a:algebraicClosure ℚ K) b c d k x y≠0)
    (p q : K) (pn : p≠0)
    (on : exceptional (a:K) b c d k (p*x+q*s) (p*y+q*t) (p*x-q*s) (p*y-q*t)=0) :
    (p*x-q*s)/(p*y-q*t)∈algebraicClosure ℚ K := by
  let L := algebraicClosure ℚ K
  let : Algebra.IsAlgebraic ℚ L := algebraicClosure.isAlgebraic ℚ K
  have alg := relative_scale (K:=K) (a:L) b c d k x y s t non p q pn (by
    simpa only [map_intCast,IntermediateField.algebraMap_apply] using on)
  have mem : q/p∈L := mem_algebraicClosure_iff'.mpr (isIntegral_trans (q/p) (isAlgebraic_iff_isIntegral.mp alg))
  have h := L.div_mem (L.sub_mem x.property (L.mul_mem mem s.property))
    (L.sub_mem y.property (L.mul_mem mem t.property))
  have fact (u v : L) : p*(u-(q/p)*(v:K))=p*u-q*v := by field_simp
  rw [←fact x s,←fact y t,mul_div_mul_left _ _ pn]
  exact h

#print axioms relative_scale
#print axioms slope_algebraic
end ThreeCubesResearch.CubicGapExceptionalBadDirections
