import PureCubic425Bound
import ResidualPadic

/-! The residual equation with coefficient 425 has integral points over
every p-adic ring although its integer points are empty. -/

namespace ThreeCubesResearch.LocalResidual425
open ResidualPadic

private theorem small2 : Smooth 425 114 2 := ⟨1,1,by decide +kernel⟩
private theorem small5 : Smooth 425 114 5 := ⟨4,0,by decide +kernel⟩
private theorem small7 : Smooth 425 114 7 := ⟨0,3,by decide +kernel⟩
private theorem small17 : Smooth 425 114 17 := ⟨6,0,by decide +kernel⟩
private theorem small19 : Smooth 425 114 19 := ⟨1,2,by decide +kernel⟩

private theorem residue {p : ℕ} [Fact p.Prime] (hp : p.Prime) (p3 : p≠3) : Smooth 425 114 p := by
  by_cases p2 : p=2
  · subst p;exact small2
  by_cases p5 : p=5
  · subst p;exact small5
  by_cases p7 : p=7
  · subst p;exact small7
  by_cases p17 : p=17
  · subst p;exact small17
  by_cases p19 : p=19
  · subst p;exact small19
  have big : 11≤p := by
    by_contra! less
    interval_cases p <;> contradiction
  have two : (2:ZMod p)≠0 := prime_ne_zero (by decide) p2
  have three : (3:ZMod p)≠0 := prime_ne_zero (by decide) p3
  have five : (5:ZMod p)≠0 := prime_ne_zero (by decide) p5
  have sv : (17:ZMod p)≠0 := prime_ne_zero (by decide) p17
  have nt : (19:ZMod p)≠0 := prime_ne_zero (by decide) p19
  have non : (425:ZMod p)≠0 := by rw [show (425:ZMod p)=5^2*17 by norm_num];exact mul_ne_zero (pow_ne_zero _ five) sv
  have target : (114:ZMod p)≠0 := by rw [show (114:ZMod p)=2*3*19 by norm_num];exact mul_ne_zero (mul_ne_zero two three) nt
  exact regular big (by simpa using non) (by simpa using target)

theorem padic (p : ℕ) [Fact p.Prime] : ∃ z u : ℤ_[p], z^3+425*u^3=114 := by
  by_cases h : p=3
  · subst p
    obtain ⟨z,hz⟩ := PairSumFibers.three_lift 539 (-1) (by decide) (by decide)
    exact ⟨z,-1,by push_cast at hz;linear_combination hz⟩
  simpa using lift (residue Fact.out h)

theorem local_global :
    (∀ (p : ℕ) [Fact p.Prime], ∃ z u : ℤ_[p], z^3+425*u^3=114) ∧
      (∀ z u : ℤ, z^3+425*u^3≠114) :=
  ⟨padic,PureCubic425Bound.binomial⟩

end ThreeCubesResearch.LocalResidual425
