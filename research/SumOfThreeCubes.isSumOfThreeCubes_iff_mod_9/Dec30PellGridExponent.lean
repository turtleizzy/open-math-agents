import Dec30PellGridPeriod

/-! The sum of the independently chosen exponents works at every selected prime. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

namespace Seed
variable (s : Seed n P)

variable (S : Finset ℕ) (m : ℕ → ℕ) (t : ℕ → ℤ)

def Supply :=
  ∀ p ∈ S, ∃ j : ℕ, (∀ q ∈ S, q≠p → m q ∣ j) ∧ s.Hit p (t p) j

theorem exponent (per : ∀ p ∈ S, s.Period p (m p)) (h : s.Supply S m t) :
    ∃ k : ℕ, ∀ p ∈ S, s.Hit p (t p) k := by
  classical
  unfold Supply at h
  choose! f w e using h
  refine ⟨∑ p ∈ S, f p,?_⟩
  intro p hp
  have g : m p ∣ ∑ q ∈ S.erase p, f q := by
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨ne,u⟩ := Finset.mem_erase.mp hq
    exact w q u p hp ne.symm
  rw [← S.sum_erase_add f hp,add_comm]
  exact (e p hp).add (per p hp) g

def other (S : Finset ℕ) (m : ℕ → ℕ) (p : ℕ) : ℕ :=
  ∏ q ∈ S.erase p, m q

theorem supply_of_product
    (h : ∀ p ∈ S, ∃ j, s.Hit p (t p) (other S m p*j)) : s.Supply S m t := by
  intro p hp
  obtain ⟨j,e⟩ := h p hp
  exact ⟨_,fun q hq ne => dvd_mul_of_dvd_left
    (Finset.dvd_prod_of_mem m (Finset.mem_erase.mpr ⟨ne,hq⟩)) _,e⟩

#print axioms exponent
#print axioms supply_of_product
end Seed

end ThreeCubesResearch.PellGrid
