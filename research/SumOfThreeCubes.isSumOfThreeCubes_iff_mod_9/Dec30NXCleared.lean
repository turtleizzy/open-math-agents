import Dec30NXSpin

/-! A common quartic denominator and three cubic numerators in the entries of one flag. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 2000000

def trE (u : Eis) : ℤ := 2*u.re-u.im

theorem trE_cast (u : Eis) : (trE u:Eis) = u+star u := by
  apply QuadraticAlgebra.ext <;> simp [trE,re_star,im_star] <;> ring

def denominator (v : Vec Eis) : ℤ := 3*kappa v*gamma v

def coord (f : Eis → Eis → Eis → Eis → Eis → Eis) (v : Vec Eis) (p : Eis) : ℤ :=
  trE (p*f W (star W) (star v.r) (star v.s) (star v.t))

def triples (v : Vec Eis) (p : Eis) : Vec ℤ := ⟨coord rx v p,coord ry v p,coord rz v p⟩

theorem cast_rx (v : Vec Eis) (p : Eis) :
    ((triples v p).r:Eis)=p*rx W (star W) (star v.r) (star v.s) (star v.t)+
      star p*rx (star W) W v.r v.s v.t := by
  simp only [triples,coord,trE_cast,rx,star_neg,star_mul,star_add,star_pow,star_star]
  ring

theorem cast_ry (v : Vec Eis) (p : Eis) :
    ((triples v p).s:Eis)=p*ry W (star W) (star v.r) (star v.s) (star v.t)+
      star p*ry (star W) W v.r v.s v.t := by
  simp only [triples,coord,trE_cast,ry,star_neg,star_mul,star_add,star_pow,star_star]
  ring

theorem cast_rz (v : Vec Eis) (p : Eis) :
    ((triples v p).t:Eis)=p*rz W (star W) (star v.r) (star v.s) (star v.t)+
      star p*rz (star W) W v.r v.s v.t := by
  simp only [triples,coord,trE_cast,rz,star_mul,star_add,star_pow,star_star]
  ring

theorem cleared {v : Vec Eis} {x y z : ℤ} {p : Eis}
    (h : v.r*star v.r+v.s*star v.t+v.t*star v.s=0)
    (g : Edge W (star W) v.r v.s v.t (star v.r) (star v.s) (star v.t) x y z p) :
    triples v p = sc (denominator v) ⟨x,y,z⟩ := by
  have j : Edge (star W) W (star v.r) (star v.s) (star v.t) v.r v.s v.t x y z (star p) := by
    have k₁ := congrArg star g.f
    have k₂ := congrArg star g.g
    have k₃ := congrArg star g.h
    simp only [star_add,star_sub,star_mul,star_one,star_pow,star_intCast,star_star] at k₁ k₂ k₃
    constructor
    · linear_combination k₁
    · linear_combination k₂
    · linear_combination k₃
  obtain ⟨u,t,r⟩ := inversion Wtrace Wnorm h g j
  have e : (denominator v:Eis)=modulus v := (modulus_formula v).symm
  apply Vec.ext <;> apply Int.cast_injective (α:=Eis) <;>
    simp only [sc,Int.cast_mul,e,cast_rx,cast_ry,cast_rz]
  · exact u.symm
  · exact t.symm
  · exact r.symm

#print axioms trE_cast
#print axioms cast_rx
#print axioms cast_ry
#print axioms cast_rz
#print axioms cleared

end ThreeCubesResearch.NX
