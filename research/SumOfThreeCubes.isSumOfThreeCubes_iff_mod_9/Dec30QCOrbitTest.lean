import Dec30QCOrbitIff
import Dec30QCOrbitDecode

/-! An exact test on the isotropic cone for the signed three-cubes conjecture. -/
namespace ThreeCubesResearch.QC

namespace Sim
open NormGrid FX.Unitary EisensteinResidual SumOfThreeCubes

def Found (n : ℤ) : Prop :=
  ∃ (q : Eis) (u : Vec Eis), q.norm ≤ twistBound n ∧ Test n q u

theorem ordered_test {n x y z : ℤ} (hn : ¬ ∃ c : ℤ, c^3=n)
    (eq : x^3+y^3+z^3=n) :
    ∃ (q : Eis) (u : Vec Eis), q.norm ≤ twistBound n ∧ Test n q u ∧
      d n u = q.norm * (y+z) ∧ f n u = -d n u*x ∧
      out n q u = (d n u:Eis)^2 * beta y z := by
  obtain ⟨q,T,hq,hb,he,hg,hd⟩ := lift hn eq
  obtain ⟨hh,hr,hf,hc⟩ := extract hq he hg hd
  have hs : y+z≠0 := by
    intro hs
    exact hn ⟨x,by rw [show y = -z by omega] at eq; linear_combination eq⟩
  have h0 : d n (row T) ≠ 0 := hr.symm ▸ mul_ne_zero (EisensteinResidual.norm_pos hq).ne' hs
  exact ⟨q,row T,hb,⟨h0,hh,(mark_of_column h0 hc).mpr hr,_,hc⟩,hr,hf,hc⟩

theorem found_iff {n : ℤ} (hn : ¬ ∃ c : ℤ, c^3=n) :
    IsSumOfThreeCubes n ↔ Found n := by
  constructor
  · rintro ⟨x,y,z,eq⟩
    obtain ⟨q,u,hq,t,_⟩ := ordered_test hn eq.symm
    exact ⟨q,u,hq,t⟩
  · rintro ⟨q,u,_,t⟩
    obtain ⟨b,hb⟩ := t.divides
    obtain ⟨x,_,eq⟩ := recover_column t hb
    exact ⟨x,b.re,b.im,eq.symm⟩

theorem orbit_test_iff :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → (¬ ∃ a : ℤ, a^3=n) → Found n := by
  constructor
  · exact fun nrm n h hn => (found_iff hn).mp ((nrm n).mpr h)
  · intro f n
    refine ⟨mod_9_of_isSumOfThreeCubes n,fun ha => ?_⟩
    by_cases hn : ∃ a : ℤ, a^3=n
    · obtain ⟨a,rfl⟩ := hn
      exact ⟨a,0,0,by simp⟩
    · exact (found_iff hn).mpr (f n ha hn)

#print axioms ordered_test
#print axioms found_iff
#print axioms orbit_test_iff

end Sim

end ThreeCubesResearch.QC
