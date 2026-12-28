import Dec28MarkedDeliver

/-! Leading terms of the moving curve, norm and projected coordinate. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t Y d β : ℤ} {P M : ℕ} {U : Vec ℤ} {T : Eis}
variable {a b c i v L : ℤ} {S : Eis}
open Dickson (Lead)

theorem curve_six (a b c u : ℤ) :
    Lead 6 (fun i => curve a b c ((u*i)^3)) (a*u^6) := by
  have z : Lead 1 (fun i => u*i) u := by simpa using Lead.var.scale u
  simpa [curve,←pow_mul] using ((((z.pow 3).pow 2).scale a).add
    (lag ((z.pow 3).scale b) (by decide : 3≠0))).add (Lead.small c (by decide : 6≠0))

theorem raw_six {k : ℕ → ℤ} (n : ℤ) (h : Lead 6 k a) :
    Lead 24 (fun i => rawC n (k i)) (a^4) ∧
    Lead 18 (fun i => rawD n (k i)) (4*a^3) := by
  constructor
  · simpa [rawC] using (h.pow 4).add (lag (s:=18) (h.scale (8*n)) (by decide))
  simpa [rawD] using ((h.pow 3).sub (Lead.small n (by decide : 18≠0))).scale 4

theorem rotor_growth (n v w : ℤ) (S : Eis) :
    Lead 12 (fun i => (rotor S n (v*(w*i)^2)).norm) (S.norm*(27*n^2*v^6*w^12)) ∧
    Lead 6 (fun i => ell (rotor S n (v*(w*i)^2))) (9*n*difference S*v^3*w^6) := by
  have z : Lead 1 (fun i => w*i) w := by simpa using Lead.var.scale w
  have y := (z.pow 2).scale v
  constructor
  · simp only [rotor_norm,normSix]
    rw [show S.norm*(27*n^2*v^6*w^12)=S.norm*(0+27*n^2*(v*w^2)^6) by ring]
    exact
      ((Lead.small 1 (by decide : 12≠0)).add ((y.pow 6).scale (27*n^2))).scale S.norm
  simp only [rotor_sum]
  rw [show 9*n*difference S*v^3*w^6=0+9*n*difference S*(v*w^2)^3 by ring]
  exact
    (Lead.small (ell S) (by decide : 6≠0)).add ((y.pow 3).scale (9*n*difference S))

#print axioms curve_six
#print axioms raw_six
#print axioms rotor_growth

end ThreeCubesResearch.CubicBalance
