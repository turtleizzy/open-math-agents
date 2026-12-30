import Dec30NXResidue

/-! The second cubic test clears gamma after multiplication by the norm of the middle entry. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 5000000

theorem at_g_x {v : Vec Eis} (h : zeroLine v) (p : Eis) :
    v.s.norm*(triples v p).r =
      3*(v.r.norm+kappa v)*rightTest v p+
      gamma v*((p*star v.r*(star v.s)^2).re-2*(p*star v.r*(star v.s)^2).im) := by
  have t : v.s.norm*(triples v p).r =
      3*(v.r.norm+kappa v)*rightTest v p+
      gamma v*((p*star v.r*(star v.s)^2).re-2*(p*star v.r*(star v.s)^2).im)+
      (trE (W*p*(star v.s)^3)-trE ((2+W)*p*star v.r*star v.s*star v.t))*
      (v.r.norm+trE (v.t*star v.s)) := by
    simp [rightTest,triples,coord,rx,trE,kappa,gamma,norm_formula,W,pow_succ]
    ring
  rwa [zero_sum h,mul_zero,add_zero] at t

theorem at_g_y {v : Vec Eis} (h : zeroLine v) (p : Eis) :
    v.s.norm*(triples v p).s =
      -3*(pairProd v).im*rightTest v p-
      gamma v*((p*(star v.s)^3).re+(p*(star v.s)^3).im) := by
  have t : v.s.norm*(triples v p).s =
      -3*(pairProd v).im*rightTest v p-
      gamma v*((p*(star v.s)^3).re+(p*(star v.s)^3).im)-
      trE (W*p*(star v.s)^2*star v.t)*(v.r.norm+trE (v.t*star v.s)) := by
    simp [pairProd,rightTest,triples,coord,ry,trE,gamma,norm_formula,W,pow_succ]
    ring
  rwa [zero_sum h,mul_zero,sub_zero] at t

theorem at_g_z {v : Vec Eis} (h : zeroLine v) (p : Eis) :
    v.s.norm*(triples v p).t =
      -3*(pairProd v).re*rightTest v p-gamma v*trE (p*(star v.s)^3) := by
  have t : v.s.norm*(triples v p).t =
      -3*(pairProd v).re*rightTest v p-gamma v*trE (p*(star v.s)^3)+
      trE (p*(star v.s)^2*star v.t)*(v.r.norm+trE (v.t*star v.s)) := by
    simp [pairProd,rightTest,triples,coord,rz,trE,gamma,norm_formula,W,pow_succ]
    ring
  rwa [zero_sum h,mul_zero,add_zero] at t

#print axioms at_g_x
#print axioms at_g_y
#print axioms at_g_z

end ThreeCubesResearch.NX
