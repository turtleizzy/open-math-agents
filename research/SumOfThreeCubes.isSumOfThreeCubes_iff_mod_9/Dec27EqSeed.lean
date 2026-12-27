import Dec26GCMatrix

/-! Integral seeds with all three trace tests equal to one. -/
namespace ThreeCubesResearch.EqualTests
open Matrix Dec26GCMatrix

structure Row (n t : ℤ) (U : Mat) : Prop where
  level : U.det=n
  zero : U.trace=0
  sq : (U*U).trace=0
  first : (U*M 1 0 0).trace=t
  second : (U*M 0 1 0).trace=t
  third : (U*M 0 0 1).trace=t

def rad (j : ℤ) := 3*j^2-3*j+1
def base (j : ℤ) := j*(1-3*j)

def seed (j u : ℤ) : Mat :=
  !![j,-j-u,-3*j^2-j+2*u-1;
    -rad j,-rad j-j+u,3*j^2-2*j+u;
    rad j,2*j-u-1,rad j-u]

def evenSeed (u : ℤ) : Mat :=
  !![-1,-u-2,2*u-3; -1,u,u+2; 1,-u,1-u]

theorem progression (j u : ℤ) :
    Row (base j^3+rad j*(3*u-2)) 1 (seed j u) := by
  constructor <;>
    simp [trace_fin_three,det_fin_three,M,seed,rad,base] <;> ring

theorem even_progression (u : ℤ) :
    Row (-6*(u+1)) 1 (evenSeed u) := by
  constructor <;> simp [trace_fin_three,det_fin_three,M,evenSeed] <;> ring

#print axioms progression
#print axioms even_progression

end ThreeCubesResearch.EqualTests
