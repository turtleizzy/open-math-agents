import Dec30APMark

/-! Every rational noncube integer has a prime valuation nonzero modulo three. -/
namespace ThreeCubesResearch.AP

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open CubeDetect
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {u' : ℤ} {T : List ℤ}

variable {f g : ℤ → ZMod 3} {x y : ℤ}

def ord (p : ℕ) (m : ℤ) : ZMod 3 := m.natAbs.factorization p

theorem ord_mark (p : ℕ) : Mark (ord p) := by
  intro a b i j
  simp only [ord,Int.natAbs_mul,Nat.factorization_mul (Int.natAbs_ne_zero.mpr i)
    (Int.natAbs_ne_zero.mpr j),Finsupp.add_apply,Nat.cast_add]

theorem separates (n : Noncube m) : ∃ f, Mark f ∧ f m≠0 := by
  by_contra w
  have a (p : ℕ) : 3 ∣ m.natAbs.factorization p :=
    (ZMod.natCast_eq_zero_iff _ 3).mp (Classical.byContradiction fun t => w ⟨ord p,ord_mark p,t⟩)
  let S := m.natAbs.factorization.support
  let z := ∏ p ∈ S, p ^ (m.natAbs.factorization p / 3)
  have t : z^3=m.natAbs := by
    unfold z
    rw [←Finset.prod_pow]
    refine Eq.trans ?_ (Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr n.ne))
    rw [Finsupp.prod]
    apply Finset.prod_congr rfl
    intro p _
    rw [←pow_mul,Nat.div_mul_cancel (a p)]
  have l : (z:ℤ)^3=m.natAbs := by exact_mod_cast t
  by_cases k : 0≤ m
  · rw [Int.natAbs_of_nonneg k] at l
    exact n z (by exact_mod_cast l)
  rw [←Int.natAbs_neg m, Int.natAbs_of_nonneg (by omega : 0≤ -m)] at l
  apply n (-(z:ℚ))
  have e : (z:ℚ)^3=-(m:ℚ) := by exact_mod_cast l
  linear_combination -e

#print axioms separates
end

end ThreeCubesResearch.AP
