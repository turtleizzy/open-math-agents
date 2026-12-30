import Dec29ICNLineLift

/-! The sextic inverse equation, including a separability test in characteristic zero. -/

namespace ThreeCubesResearch.ICN.Line

variable {R : Type*} [CommRing R]

def inverse (a b c n l : R) :=
  (2*l-1)*(2-l)^2*c^3 - (1-l)^3*(a+b)^3 + n*(1+l)*(2-l)^2*(1-l)^3

theorem inverse_identity (x y z l : R) :
    let a := x+y-l*x
    let b := x+y-l*y
    let c := (1-l)*z
    inverse a b c (total a b c) l =
      l^2*(2-l)^3*(1-l)^3*(l*total x y z - 3*x*y*(x+y)) := by
  dsimp only
  unfold inverse total
  ring

theorem exceptional (a b c : R) :
    inverse a b c (total a b c) 0 = 3*(a+b)*(a-b)^2 ∧
    inverse a b c (total a b c) 1 = c^3 ∧
    inverse a b c (total a b c) 2 = (a+b)^3 := by
  unfold inverse total
  refine ⟨?_,?_,?_⟩ <;> ring

theorem special (t : R) :
    let f := 4*t^6 - 24*t^5 + 48*t^4 - 33*t^3 + 3*t - 1
    let g := 24*t^5 - 120*t^4 + 192*t^3 - 99*t^2 + 3
    inverse 1 2 3 36 t = -9*f ∧
    (5328*t^4-23304*t^3+29928*t^2-8610*t-4329)*f +
      (-888*t^5+4772*t^4-7984*t^3+3538*t^2+1459*t-456)*g = 2961 := by
  dsimp only
  unfold inverse
  constructor <;> ring

#print axioms inverse_identity
#print axioms exceptional
#print axioms special

end ThreeCubesResearch.ICN.Line
