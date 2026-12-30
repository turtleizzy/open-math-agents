import Dec30NXMinors

/-! Two integral linear functionals of the three trace coordinates recover the separate cubic tests. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 2000000

def pairProd (v : Vec Eis) := v.r*star v.s
def leftTest (v : Vec Eis) (p : Eis) : ℤ :=
  let L := p*star v.r*(star v.s)^2
  L.re+L.im
def rightTest (v : Vec Eis) (p : Eis) : ℤ :=
  (p*(star v.s)^3).re+(star p*v.r*v.s*v.t).re

theorem zero_sum {v : Vec Eis} (h : zeroLine v) :
    v.r.norm+trE (v.t*star v.s)=0 := by
  apply Int.cast_injective (α:=Eis)
  rw [Int.cast_add,norm_eis,trE_cast,star_mul,star_star,Int.cast_zero]
  unfold zeroLine at h
  linear_combination h

set_option maxHeartbeats 5000000

theorem split_left {v : Vec Eis} (h : zeroLine v) (p : Eis) :
    (pairProd v).re*(triples v p).s-(pairProd v).im*(triples v p).t =
      -gamma v*leftTest v p := by
  have q := zero_sum h
  have t : (pairProd v).re*(triples v p).s-(pairProd v).im*(triples v p).t+
      gamma v*leftTest v p =
      -trE (W*p*star v.r*star v.s*star v.t)*(v.r.norm+trE (v.t*star v.s)) := by
    simp [pairProd,leftTest,triples,coord,ry,rz,trE,gamma,norm_formula,W,sq]
    ring
  rw [q] at t
  linear_combination t

theorem split_right {v : Vec Eis} (h : zeroLine v) (p : Eis) :
    v.s.norm*(triples v p).r+((pairProd v).im-(pairProd v).re)*(triples v p).s+
      (pairProd v).re*(triples v p).t = 3*kappa v*rightTest v p := by
  have q := zero_sum h
  have t : v.s.norm*(triples v p).r+((pairProd v).im-(pairProd v).re)*(triples v p).s+
      (pairProd v).re*(triples v p).t-3*kappa v*rightTest v p =
      (trE (W*p*(star v.s)^3)-trE (p*star v.r*star v.s*star v.t))*
        (v.r.norm+trE (v.t*star v.s)) := by
    simp [pairProd,rightTest,triples,coord,rx,ry,rz,trE,kappa,norm_formula,W,sq,pow_succ]
    ring
  rw [q] at t
  linear_combination t

#print axioms zero_sum
#print axioms split_left
#print axioms split_right

end ThreeCubesResearch.NX
