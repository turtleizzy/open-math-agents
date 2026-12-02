import ResidualPadic
import Residual646

/-! The cofactor 646 also gives an everywhere locally integral binomial
equation with no integer point. -/

namespace ThreeCubesResearch.LocalResidual646
open ResidualPadic

private theorem common {p : ℕ} [Fact p.Prime] (u : ℤ) (value : 17*(u:ZMod p)^3-3=0)
    (slope : 3*17*(u:ZMod p)^2≠0) : ∃ z v : ℤ_[p], z^3+646*v^3=114 := by
  obtain ⟨v,h⟩ := simple (p:=p) 17 (-3) u (by push_cast;linear_combination value) (by simpa using slope)
  refine ⟨0,v,?_⟩
  push_cast at h
  linear_combination 38*h

private theorem unit2 : 17*(1:ZMod 2)^3-3=0 ∧ 3*17*(1:ZMod 2)^2≠0 := by decide +kernel
private theorem unit19 : 17*(2:ZMod 19)^3-3=0 ∧ 3*17*(2:ZMod 19)^2≠0 := by decide +kernel
private theorem small5 : Smooth 646 114 5 := ⟨4,0,by decide +kernel⟩
private theorem small7 : Smooth 646 114 7 := ⟨0,1,by decide +kernel⟩
private theorem small17 : Smooth 646 114 17 := ⟨6,0,by decide +kernel⟩

theorem padic (p : ℕ) [Fact p.Prime] : ∃ z u : ℤ_[p], z^3+646*u^3=114 := by
  by_cases p2 : p=2
  · subst p;exact common (p:=2) 1 unit2.1 unit2.2
  by_cases p19 : p=19
  · subst p;exact common (p:=19) 2 unit19.1 unit19.2
  by_cases p3 : p=3
  · subst p
    obtain ⟨z,hz⟩ := PairSumFibers.three_lift (-532) 2 (by decide) (by decide)
    exact ⟨z,1,by push_cast at hz;linear_combination hz⟩
  apply lift (m:=646) (n:=114)
  by_cases p5 : p=5
  · subst p;exact small5
  by_cases p7 : p=7
  · subst p;exact small7
  by_cases p17 : p=17
  · subst p;exact small17
  have hp : p.Prime := Fact.out
  apply regular
  · by_contra! small
    interval_cases p <;> contradiction
  · push_cast
    rw [show (646:ZMod p)=2*17*19 by norm_num]
    exact mul_ne_zero (mul_ne_zero (prime_ne_zero (by decide) p2) (prime_ne_zero (by decide) p17))
      (prime_ne_zero (by decide) p19)
  · push_cast
    rw [show (114:ZMod p)=2*3*19 by norm_num]
    exact mul_ne_zero (mul_ne_zero (prime_ne_zero (by decide) p2) (prime_ne_zero (by decide) p3))
      (prime_ne_zero (by decide) p19)

theorem local_global :
    (∀ (p : ℕ) [Fact p.Prime], ∃ z u : ℤ_[p], z^3+646*u^3=114) ∧
      (∀ z u : ℤ, z^3+646*u^3≠114) :=
  ⟨padic,Residual646.binomial⟩

end ThreeCubesResearch.LocalResidual646
