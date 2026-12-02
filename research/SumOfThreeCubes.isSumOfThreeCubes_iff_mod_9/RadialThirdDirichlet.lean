module

public import RadialThirdPrimeProgression
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum

namespace ThreeCubesResearch.RadialThirdPrimeProgression

/-- Arbitrarily large admissible prime targets on which all necessary
integer equations for a radial third with a sole nonidentity pole fail. -/
public theorem unbounded_prime_obstruction (B : ℕ) :
    ∃ p>B, p.Prime ∧ p%9=1 ∧ ∀ d S W z : ℤ,
      d^2∣4*(p:ℤ)^3 → S*W^2≠0 → S*W^2=(p:ℤ)-d →
      S^3+4*z^3=(p:ℤ)+3*d → False := by
  have hcop : IsCoprime (5378773663:ℤ) (36832902561:ℕ) :=
    ⟨-499119794,72887343,by norm_num⟩
  obtain ⟨p,hp,hpr,hmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (max B 100) (by decide : (36832902561:ℕ)≠0) hcop
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hmod
  change (5378773663:ℤ)-p=36832902561*k at hk
  have he : (p:ℤ)=5378773663+36832902561*(-k) := by omega
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hpr)
  refine ⟨p,by omega,hpr,by omega,?_⟩
  intro d S W z
  exact no_integral_data (-k) p d S W z pp (by omega) he

end ThreeCubesResearch.RadialThirdPrimeProgression
#print axioms ThreeCubesResearch.RadialThirdPrimeProgression.unbounded_prime_obstruction
