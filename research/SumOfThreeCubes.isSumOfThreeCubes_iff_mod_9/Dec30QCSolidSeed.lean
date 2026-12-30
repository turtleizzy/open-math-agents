import Dec30QCSolidDegree
import Dec30QCFlagShape

/-! A three-parameter vector in the evaluation lattice with its exact normalized norm. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

open NormGrid

namespace Seed

def u (β : Eis) (r t : ℤ) := (r:Eis)+star β*t
def v (β : Eis) (k t : ℤ) := star β*t*((k:Eis)*(W-star W))

def vector (β : Eis) (x k r s t : ℤ) : Vec Eis :=
  ⟨β*u β r t-(x:Eis)*s,(s:Eis),β*v β k t⟩

def coeff (β : Eis) (n x e k r s t : ℤ) :=
  β^2*(u β r t)^3-3*(x:Eis)*s*β*(u β r t)^2+
    3*(x:Eis)^2*(s:Eis)^2*u β r t+(e:Eis)*star β*(s:Eis)^3+
    (n:Eis)^2*β^2*(v β k t)^3-
    3*(n:Eis)*(β*u β r t-(x:Eis)*s)*s*v β k t

variable (β : Eis) (n x e k r s t : ℤ)

theorem eval : β ∣ ev (x:Eis) (vector β x k r s t) := by
  refine ⟨u β r t+v β k t*(x:Eis)^2,?_⟩
  simp only [ev,vector]
  ring

theorem norm (h : (x:Eis)^3+(e:Eis)*β*star β=n) :
    N (n:Eis) (vector β x k r s t)=coeff β n x e k r s t*β := by
  simp only [vector,N,coeff]
  linear_combination -(s:Eis)^3*h

theorem first : coeff β n x e k 1 0 0=β^2 := by simp [coeff,u,v]

theorem second :
    coeff β n x e k r 1 0=β^2*(r:Eis)^3-3*(x:Eis)*β*(r:Eis)^2+
      3*(x:Eis)^2*r+(e:Eis)*star β := by simp [coeff,u,v]

def trial (x e h r : ℤ) :=
  (e*h+3*x^2*r)*(3*x^2*r-3*x*h*r^2+h^2*r^3)

theorem formula :
    let h := Tr β
    (coeff β n x e k r 1 0).norm=trial x e h r+
      β.norm*(β.norm*r^6-3*x*h*r^5+3*x^2*r^4+e^2-3*e*h*r^3+6*x*e*r^2) := by
  rw [second]
  obtain ⟨_,_⟩ := β
  simp only [Tr,trial,norm_formula,star_mk,re_add,im_add,re_sub,im_sub,
    re_mul,im_mul,sq,←Int.cast_pow,re_intCast,im_intCast,Int.cast_id,
    re_ofNat,im_ofNat]
  ring

end Seed

#print axioms Seed.eval
#print axioms Seed.norm
#print axioms Seed.formula

end Flag.Solid

end ThreeCubesResearch.QC
