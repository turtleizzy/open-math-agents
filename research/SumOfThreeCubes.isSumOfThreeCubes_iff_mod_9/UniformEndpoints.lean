import UniformFirstPath

/-! The three possible infinities and the exact signed scalar and
permutation of a reflected chord endpoint. -/
namespace ThreeCubesResearch.UniformEndpoints
open CubicPath UniformFirstPath UniformProjection UniformFiberBezout

def axis (j : Fin 14) : Fin 3 := if seedIndex j=6 then 0 else 2
def other (o : Bool) : Fin 3 := if o then 0 else 1

def inf {R : Type*} [CommRing R] (i : Fin 3) (a : R) : Point R :=
  if i=0 then ![0,a,-a,0] else if i=1 then ![a,0,-a,0] else ![a,-a,0,0]

def refl {R : Type*} (i : Fin 3) (p : Point R) : Point R :=
  if i=0 then ![p 0,p 2,p 1,p 3] else if i=1 then ![p 2,p 1,p 0,p 3] else ![p 1,p 0,p 2,p 3]

def pair {R : Type*} [Add R] (i : Fin 3) (p : Point R) : R :=
  if i=0 then p 1+p 2 else if i=1 then p 0+p 2 else p 0+p 1

theorem left {R : Type*} [CommRing R] (n : R) (i : Fin 3) (a : R) (p : Point R) :
    CubicPath.chord n (inf i a) p=scale (-(a^2)*pair i p) (refl i p) := by
  funext j; fin_cases i <;> fin_cases j <;> simp [inf,refl,pair,CubicPath.chord,CubicPath.mix,scale] <;> ring

theorem right {R : Type*} [CommRing R] (n : R) (i : Fin 3) (a : R) (p : Point R) :
    CubicPath.chord n p (inf i a)=scale (a^2*pair i p) (refl i p) := by
  funext j; fin_cases i <;> fin_cases j <;> simp [inf,refl,pair,CubicPath.chord,CubicPath.mix,scale] <;> ring

theorem distinct : ∀ j : Fin 14, axis j≠other (omitZero j) := by decide +kernel

theorem perm_inf {R : Type*} [CommRing R] (o : Bool) (s : R) :
    rho o (inf 2 s)=inf (other o) s := by
  cases o <;> funext i <;> fin_cases i <;> rfl

theorem first_inf (j : Fin 14) : initial j (initialScale j)=inf (axis j) (initialScale j) := by
  by_cases h : seedIndex j=6 <;> simp [initial,axis,inf,h]

#print axioms left
#print axioms right
end ThreeCubesResearch.UniformEndpoints
