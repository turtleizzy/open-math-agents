import Dec30SieveLoss

/-! Arbitrarily small positive coprime proportions using only primes beyond a fixed cutoff. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable {S T U : Finset ℕ}

variable {L M : ℕ}

theorem rho_pos (a : Primes S) : 0< rho S := prod_pos fun p i => thin_pos (a p i)

theorem mass_large (L : ℕ) (b : ℝ) :
    ∃ S : Finset ℕ, Large L S ∧ b < ∑ p ∈ S, (1:ℝ)/p := by
  by_contra! g
  apply not_summable_one_div_on_primes
  let w := fun p : ℕ => if p.Prime ∧ L+4< p then 1/(p:ℝ) else 0
  have h : Summable w := by
    refine summable_of_sum_le (c:=b) ?_ ?_
    · intro p
      dsimp only [w]
      split <;> positivity
    intro T
    dsimp only [w]
    rw [←sum_filter]
    exact g _ (fun _ i => (mem_filter.mp i).2)
  apply h.congr_atTop
  filter_upwards [eventually_gt_atTop (L+4)] with n i
  simp [w,Set.indicator,i]

theorem small_rho (L : ℕ) (ε : ℝ) (b : 0<ε) :
    ∃ S : Finset ℕ, Large L S ∧ rho S < ε := by
  obtain ⟨S,a,l⟩ := mass_large L (-(Real.log ε))
  refine ⟨S,a,?_⟩
  have e (p : ℕ) (i : p ∈ S) : thin p ≤ Real.exp (-(1/(p:ℝ))) := by
    have v : (p:ℝ)≠0 := by exact_mod_cast (a p i).1.ne_zero
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    unfold thin
    field_simp
    ring
  apply lt_of_le_of_lt (prod_le_prod (fun p i => (thin_pos (a p i).1).le) e)
  rw [←Real.exp_sum,sum_neg_distrib,←Real.lt_log_iff_exp_lt b]
  linarith only [l]

theorem dense_classes (u : 0< L) (g : Large L S) :
    ∃ A : Finset (ZMod (modulus S*L)), family L S A ∧
      rho S/(2*L.totient) ≤ density A := by
  obtain ⟨A,h,z⟩ := construct u g
  refine ⟨A,h,?_⟩
  rw [z,←div_div]
  exact div_le_div_of_nonneg_right (lower_loss g) (by positivity)

#print axioms small_rho
#print axioms dense_classes

end

end ThreeCubesResearch.Sieve
