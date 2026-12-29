import Dec28EBSecVec
import Dec28EBProject

/-! The Fourier transform of three pure cubic elements simplifies all three equations of the fixed lift. -/
namespace ThreeCubesResearch.CycleGrid

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

variable (n : ℤ) (X Y Z : Vec ℤ)

/-- The forward cyclic sum. Reversing the last two variables gives the reverse sum. -/
def cycle : Vec ℤ := plus (mul n (adj n X) Y)
  (plus (mul n (adj n Y) Z) (mul n (adj n Z) X))

def realPart := plus X (plus Y Z)

/-- Rotate the Fourier coefficient X + ω²Y + ωZ by θ ↦ ωθ. -/
def mode : Vec Eis :=
  ⟨⟨X.r-Y.r,Z.r-Y.r⟩, ⟨Y.s-Z.s,X.s-Z.s⟩, ⟨Z.t-X.t,Y.t-X.t⟩⟩

def pole := mul n (realPart X Y Z) (factor n (mode X Y Z))
def col := N (n:Eis) (mode X Y Z)

set_option maxHeartbeats 2500000 in
theorem forward : (pole n X Y Z).s = 3*(cycle n X Y Z).s := by
  simp only [pole,realPart,cycle,plus,mul,factor,mode,pol,norm_eq,adj]
  ring

set_option maxHeartbeats 2500000 in
theorem reverse : (pole n X Y Z).t = 3*(cycle n X Z Y).t := by
  simp only [pole,realPart,cycle,plus,mul,factor,mode,pol,norm_eq,adj]
  ring

set_option maxHeartbeats 4000000 in
theorem balance : N n (realPart X Y Z) - ((col n X Y Z).re + (col n X Y Z).im)
    = 9*(cycle n X Y Z).r := by
  simp only [col,realPart,cycle,plus,mul,N,mode,adj,pow_succ,pow_zero,
    re_mul,im_mul,re_add,im_add,re_sub,im_sub,re_one,im_one,re_intCast,im_intCast,
    re_ofNat,im_ofNat,Int.cast_id]
  ring

#print axioms forward
#print axioms reverse
#print axioms balance

end ThreeCubesResearch.CycleGrid
