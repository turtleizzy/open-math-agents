import CubicGapExceptionalParametrization
import Mathlib.Tactic.LinearCombination

/-! A rational polynomial family approaches a polar-null base direction,
with its rescaled shift remaining close to the prescribed direction. -/
namespace ThreeCubesResearch.CubicGapExceptionalPolarGerm
open CubicGapExceptionalContraction CubicGapExceptionalParametrization Topology Filter
variable {K : Type*} [CommRing K]

def input (x y s t e : K) : Fin 4→K := ![x,y,e*s,e*t]
def scalar (a b c d k x y s t e : K) := move a b c d k (invol k (input x y s t e))
def normalized (a b c d k x y s t e : K) : Fin 4→K :=
  let Z := scalar a b c d k x y s t e
  let C := level a b c d k s t
  ![Z*x-k^2*e^4*C*t,Z*y-k*e^4*C*s,Z*s-k^2*e^2*C*y,Z*t-k*e^2*C*x]

theorem defect (a b c d k x y s t e : K) (null : polar a b c d s t x y=0) :
    move a b c d k (input x y s t e)= -e^3*level a b c d k s t := by
  dsimp [input,move,exceptional,level,polar] at null ⊢; linear_combination k*e*null

theorem recovery (a b c d k x y s t e : K) (null : polar a b c d s t x y=0) :
    let A := normalized a b c d k x y s t e
    retr a b c d k (input x y s t e)=input (A 0) (A 1) (A 2) (A 3) e := by
  funext j
  fin_cases j <;> dsimp [retr] <;> rw [defect _ _ _ _ _ _ _ _ _ _ null] <;>
    dsimp [normalized,scalar,invol,input] <;> ring

theorem scalar_zero (a b c d k x y s t : K) :
    scalar a b c d k x y s t 0= -k^2*polar a b c d (k*y) x x y := by
  dsimp [scalar,input,invol,move,exceptional,level,polar]; ring

theorem normalized_zero (a b c d k x y s t : K) :
    normalized a b c d k x y s t 0=fun i => scalar a b c d k x y s t 0*(![x,y,s,t] : Fin 4→K) i := by
  funext j; fin_cases j <;> simp [normalized]

theorem continuous_normalized [TopologicalSpace K] [IsTopologicalRing K] (a b c d k x y s t : K) :
    Continuous (normalized a b c d k x y s t) := by
  apply continuous_pi
  intro i; fin_cases i <;> dsimp [normalized,scalar,move,exceptional,level,polar,invol,input] <;> fun_prop

theorem tends [TopologicalSpace K] [IsTopologicalRing K] (a b c d k x y s t : K) :
    Tendsto (normalized a b c d k x y s t) (𝓝 0)
      (𝓝 (fun i => scalar a b c d k x y s t 0*(![x,y,s,t] : Fin 4→K) i)) := by
  rw [←normalized_zero]
  exact (continuous_normalized ..).tendsto 0

#print axioms recovery
#print axioms tends
end ThreeCubesResearch.CubicGapExceptionalPolarGerm
