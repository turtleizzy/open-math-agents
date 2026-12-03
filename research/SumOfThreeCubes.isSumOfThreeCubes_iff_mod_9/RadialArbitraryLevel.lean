module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.LinearCombination

/-! Local level reduction on a radial marked plane. -/
namespace ThreeCubesResearch.RadialArbitraryLevel

public theorem lower_level {R : Type*} [CommRing R] (p C U h s : R) :
    C*(p*h)^3+(p^2*U)*(p*h)*s^2 = p^3*(C*h^3+U*h*s^2) := by ring

/-- Cleared model when the resulting coefficient has valuation minus one. -/
public theorem last_level {R : Type*} [CommRing R] (p C U h s : R) :
    C*(p*h)^3+(p*U)*(p*h)*s^2 = p^2*(p*C*h^3+U*h*s^2) := by ring

/-- Integral Hessian isogeny coordinates with unrestricted middle coefficient. -/
public theorem hessian {R : Type*} [CommRing R] (C U h s : R) :
    let n:=C*h^3+U*h*s^2
    let X:=U^2*s^2-3*C*U*h^2
    let Y:=U^3*s^3+9*C*U^2*h^2*s
    Y^2=X^3+27*C*U^3*n^2 := by dsimp; ring

public theorem divided_hessian {R : Type*} [CommRing R] (C J h s : R) :
    let n:=C*h^3+3*J*h*s^2
    let X:=J^2*s^2-C*J*h^2
    let Y:=J^3*s^3+3*C*J^2*h^2*s
    Y^2=X^3+C*J^3*n^2 := by dsimp; ring

/-- A primitive repeated root modulo two at unit coefficients can lift
modulo eight only when the quadratic factor splits over Q₂. -/
public theorem repeated_root_eight (C U h s : ZMod 8)
    (hh : 4*h=4) (hs : 4*s=4) (hlev : C*h^3+U*h*s^2=0) :
    C+U=0 := by
  revert C U h s
  decide

/-- At the denominator-two coefficient terminal case, a point with
h odd and s even cannot lift to a multiple of four. -/
public theorem cleared_root_four (C U h s : ZMod 4)
    (hc : 2*C=2) (hh : 2*h=2) (hs : 2*s=0) :
    2*C*h^3+U*h*s^2≠0 := by
  revert C U h s
  decide

/-- The separated quadratic factors give a model of good reduction at two. -/
public theorem split_equation {R : Type*} [CommRing R] (C U h s a n : R)
    (ha : U*a^2 = -C) (hn : n=C*h^3+U*h*s^2) :
    U*((s+a*h)*(s-a*h)*((s+a*h)-(s-a*h)))=2*a*n := by
  rw [hn]
  linear_combination -2*a*h^3*ha

/-- The projective good curve y²−y=x³ with x=t/(u-v), y=u/(u-v). -/
public theorem split_good {R : Type*} [CommRing R] (u v t : R)
    (ht : t^3=u*v*(u-v)) :
    u^2*(u-v)-u*(u-v)^2=t^3 := by
  rw [ht]
  ring

/-- Recovered affine coordinates on the good model. -/
public theorem split_coordinates {R : Type*} [CommRing R] (a h s : R) :
    let u:=s+a*h
    let v:=s-a*h
    u-v=2*a*h ∧ 2*u-(u-v)=2*s := by dsimp; constructor <;> ring

end ThreeCubesResearch.RadialArbitraryLevel

#print axioms ThreeCubesResearch.RadialArbitraryLevel.lower_level
#print axioms ThreeCubesResearch.RadialArbitraryLevel.last_level
#print axioms ThreeCubesResearch.RadialArbitraryLevel.hessian
#print axioms ThreeCubesResearch.RadialArbitraryLevel.divided_hessian
#print axioms ThreeCubesResearch.RadialArbitraryLevel.repeated_root_eight
#print axioms ThreeCubesResearch.RadialArbitraryLevel.cleared_root_four
#print axioms ThreeCubesResearch.RadialArbitraryLevel.split_equation
#print axioms ThreeCubesResearch.RadialArbitraryLevel.split_good
#print axioms ThreeCubesResearch.RadialArbitraryLevel.split_coordinates
