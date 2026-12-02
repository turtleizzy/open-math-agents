module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Cleared formulas for global rational tripling on a radial flex plane. -/
namespace ThreeCubesResearch.RadialThirdParameter
variable {R : Type*} [CommRing R]

public def abscissaNumerator (X B : R) :=
  X^9-96*B*X^6+48*B^2*X^3+64*B^3

public def scaleDen (t : R) := 1-96*t+48*t^2+64*t^3
public def scaleNum (t : R) := 9*(1+4*t)^2
public def ordinateFactor (t : R) := (1-8*t)*(64*t^3+48*t^2+228*t+1)

/-- The two chord slopes for doubling and then adding the original point,
written with cleared denominators. -/
public theorem two_chords (X Y B : R) (h : Y^2=X^3+B) :
    let d := 2*Y
    let a := 3*X^2
    let c := a^2-2*X*d^2
    let l := c-X*d^2
    let m := -a*l-d^4
    l= -3*X*(X^3+4*B) ∧
    m^2-(c+X*d^2)*l^2=d^2*abscissaNumerator X B := by
  dsimp [abscissaNumerator]
  constructor
  · linear_combination -12*X*h
  · linear_combination
      -64*Y^2*(-4*B^2+B*X^3-4*B*Y^2+5*X^6+5*X^3*Y^2-4*Y^4)*h

/-- The factorization lifts a rational solution of the abscissa equation
to a rational ordinate. -/
public theorem ordinate_square (t : R) :
    (scaleDen t)^3+t*(scaleNum t)^3=(1+t)*(ordinateFactor t)^2 := by
  dsimp [scaleDen,scaleNum,ordinateFactor]
  ring

/-- The old abscissa obtained from a new candidate H is characterized by
this single univariate equation for t=B/X(H)^3. -/
public theorem abscissa_reparam (X t : R) :
    abscissaNumerator X (t*X^3)=X^9*scaleDen t ∧
    9*X^2*(X^3+4*(t*X^3))^2=X^8*scaleNum t := by
  dsimp [abscissaNumerator,scaleDen,scaleNum]
  constructor <;> ring

/-- The parameter on the original surface requires only the old pair
sum, pair difference and target. -/
public theorem surface_parameter (x y z n : R) (h : x^3+y^3+z^3=n) :
    -((x+y)^3+4*z^3)=3*(x+y)*(x-y)^2-4*n := by
  linear_combination -4*h

/-- Recentring the degree-nine expression isolates the origin pole at r=0
and the other poles at the cubic 1+3r-r³. -/
public theorem isolate_origin (t r : R) (ht : 4*t= -(1+3*r)) :
    scaleDen t=27*(1+3*r-r^3) ∧ scaleNum t=81*r^2 ∧
    ordinateFactor t= -81*(2*r+1)*(r^3+6*r+2) := by
  dsimp [scaleDen,scaleNum,ordinateFactor]
  constructor
  · linear_combination (16*t^2+(8-12*r)*t+(9*r^2-3*r-26))*ht
  constructor
  · linear_combination 9*(4*t-3*r+1)*ht
  · linear_combination
      (-128*t^3+(-48+96*r)*t^2+(-432+12*r-72*r^2)*t+
        (163+321*r+9*r^2+54*r^3))*ht

end ThreeCubesResearch.RadialThirdParameter

#print axioms ThreeCubesResearch.RadialThirdParameter.two_chords
#print axioms ThreeCubesResearch.RadialThirdParameter.ordinate_square
#print axioms ThreeCubesResearch.RadialThirdParameter.abscissa_reparam
#print axioms ThreeCubesResearch.RadialThirdParameter.surface_parameter
#print axioms ThreeCubesResearch.RadialThirdParameter.isolate_origin
