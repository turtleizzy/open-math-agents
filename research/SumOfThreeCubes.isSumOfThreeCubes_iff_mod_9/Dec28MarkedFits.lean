import Dec28MarkedLeads
import Dec28MarkedCoefficient

/-! Convert both leading inequalities to simultaneous strict inequalities on the moving family. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t Y d β : ℤ} {P M : ℕ} {U : Vec ℤ} {T : Eis}
variable {a b c i v L : ℤ} {S : Eis}
open Dickson (Lead)
open Filter

theorem growth_fits {K H E : ℤ} {k : ℕ → ℤ} {T : ℕ → Eis}
    (p : 0<L) (pk : 0<K) (ph : 0<H)
    (f : Near (L+1) (64*H*E) (K^3)) (s : (2*L^2)^2*E^2≤H)
    (h : Lead 6 k K) (hu : Lead 12 (fun i => (T i).norm) H)
    (hv : Lead 6 (fun i => ell (T i)) E) (n : ℤ) :
    ∀ᶠ i in atTop, Fits n L (k i) (T i) := by
  obtain ⟨a,b⟩ := fit_high p pk ph f s
  obtain ⟨c,d⟩ := raw_six n h
  have g := ((d.pow 2).mul hu).sub ((c.pow 2).scale L)
  have e : 0<(4*K^3)^2*H-L*(K^4)^2 := by
    have u := mul_lt_mul_of_pos_left a (show 0<K^6 by positivity)
    linarith only [u]
  have l := ((d.pow 3).mul hu).mul hv
  have m : Near L ((4*K^3)^3*H*E) ((K^4)^3) := by
    rw [show (4*K^3)^3*H*E=K^9*(64*H*E) by ring,show (K^4)^3=K^9*K^3 by ring]
    exact b.scale (by positivity)
  filter_upwards [beyond h (by decide) pk (80*(|n| +2)),
    beyond g (by decide) e 0,near_of_lead l (c.pow 3) (by decide) m] with i hi hj hu
  exact ⟨hi,sub_pos.mp hj,hu⟩

#print axioms growth_fits

end ThreeCubesResearch.CubicBalance
