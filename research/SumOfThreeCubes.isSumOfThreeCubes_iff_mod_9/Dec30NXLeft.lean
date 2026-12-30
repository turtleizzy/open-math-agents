import Dec30NXResidue

/-! The first cubic test clears the factor three times kappa after multiplication by the norm of the middle entry. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 5000000

theorem at_k_x {v : Vec Eis} (h : zeroLine v) (p : Eis) :
    v.s.norm*(triples v p).r =
      (trE (pairProd v)+v.t.norm)*leftTest v p+
      3*kappa v*((p*(star v.s)^3).re-(p*star v.r*star v.s*star v.t).re) := by
  have t : v.s.norm*(triples v p).r =
      (trE (pairProd v)+v.t.norm)*leftTest v p+
      3*kappa v*((p*(star v.s)^3).re-(p*star v.r*star v.s*star v.t).re)+
      trE (W*p*(star v.s)^3)*(v.r.norm+trE (v.t*star v.s)) := by
    simp [pairProd,leftTest,triples,coord,rx,trE,kappa,norm_formula,W,pow_succ]
    ring
  rwa [zero_sum h,mul_zero,add_zero] at t

theorem at_k_y {v : Vec Eis} (h : zeroLine v) (p : Eis) :
    v.s.norm*(triples v p).s =
      (v.s.norm+trE (star W*v.r*star v.t))*leftTest v p+
      3*kappa v*((p*(star v.r)^2*star v.s).im-(star p*v.s^2*v.t).re) := by
  have t : v.s.norm*(triples v p).s =
      (v.s.norm+trE (star W*v.r*star v.t))*leftTest v p+
      3*kappa v*((p*(star v.r)^2*star v.s).im-(star p*v.s^2*v.t).re)+
      trE (p*(star v.s)^2*star v.t)*(v.r.norm+trE (v.t*star v.s)) := by
    simp [leftTest,triples,coord,ry,trE,kappa,norm_formula,W,sq]
    ring
  rwa [zero_sum h,mul_zero,add_zero] at t

theorem at_k_z {v : Vec Eis} (h : zeroLine v) (p : Eis) :
    v.s.norm*(triples v p).t =
      (-v.s.norm-trE (W*v.r*star v.t))*leftTest v p+
      3*kappa v*((p*(star v.s)^2*star v.t).im-(star p*v.r^2*v.s).re) := by
  have t : v.s.norm*(triples v p).t =
      (-v.s.norm-trE (W*v.r*star v.t))*leftTest v p+
      3*kappa v*((p*(star v.s)^2*star v.t).im-(star p*v.r^2*v.s).re)+
      trE ((1+W)*p*(star v.s)^2*star v.t)*(v.r.norm+trE (v.t*star v.s)) := by
    simp [leftTest,triples,coord,rz,trE,kappa,norm_formula,W,sq]
    ring
  rwa [zero_sum h,mul_zero,add_zero] at t

#print axioms at_k_x
#print axioms at_k_y
#print axioms at_k_z

end ThreeCubesResearch.NX
