import FixedSourceExceptionalFiber

/-! Six rational sections of the fixed-source cubic arise from its three split
level directions. The incidence identity extends across every specialization. -/
namespace ThreeCubesResearch.FixedSourceExceptionalSections
open CubicGapExceptionalContraction FixedSourceExceptionalFiber
variable {K : Type*} [CommRing K]

def meet (X Y s t w z : K) : K × K × K :=
  let e := w*t-z*s
  let q := w*Y-z*X
  (e,q*s,q*t)

theorem incidence (a b c d k X Y s t w z : K) :
    let q := w*Y-z*X
    let V := meet X Y s t w z
    curve a b c d k X Y V.1 V.2.1 V.2.2 =
      k*q*(X*t-Y*s)^2*polar a b c d s t w z - q^3*level a b c d k s t := by
  dsimp only [meet]
  rw [←source]
  have hx : (w*t-z*s)*X-(w*Y-z*X)*s=(X*t-Y*s)*w := by ring
  have hy : (w*t-z*s)*Y-(w*Y-z*X)*t=(X*t-Y*s)*z := by ring
  rw [hx,hy]
  dsimp [exceptional,level,polar]
  ring

def first (k X Y s t : K) := meet X Y s t (k*t) s

def second (a b c d k X Y s t : K) :=
  let m := mixed a b c d k s t
  let f := cubic a b c d s t
  meet X Y s t (2*m*s-3*f*k*t) (2*m*t-3*f*s)

theorem sections (a b c d k X Y s t : K) (h : level a b c d k s t=0) :
    let V := first k X Y s t
    let W := second a b c d k X Y s t
    curve a b c d k X Y V.1 V.2.1 V.2.2=0 ∧
    curve a b c d k X Y W.1 W.2.1 W.2.2=0 := by
  constructor
  · dsimp only [first]
    rw [incidence,show polar a b c d s t (k*t) s=0 from h,h]
    ring
  · dsimp only [second]
    rw [incidence,(kernel_seed a b c d k s t).1,h]
    ring

#print axioms incidence
#print axioms sections
end ThreeCubesResearch.FixedSourceExceptionalSections
