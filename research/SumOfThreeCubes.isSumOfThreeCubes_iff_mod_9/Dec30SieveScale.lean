import Dec30SieveDensity

/-! Comparing the prime mass on the sequence of sixteenth powers. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter Topology
open ArithmeticFunction ArithmeticFunction.vonMangoldt
set_option maxHeartbeats 1200000

variable {C D : ℝ}

variable {q : ℕ} [NeZero q] {s : ℝ}

theorem theta_mono {A B : Finset ℕ} (h : A ⊆ B) : theta A ≤ theta B := by
  refine sum_le_sum_of_subset_of_nonneg h ?_
  intro p _ _
  rcases p.eq_zero_or_pos with rfl|h
  · simp
  exact Real.log_nonneg (by exact_mod_cast h)

theorem theta_union (A B : Finset ℕ) : theta (A ∪ B) ≤ theta A + theta B := by
  have h : theta (A ∪ B) + theta (A ∩ B) = theta A + theta B :=
    Finset.sum_union_inter
  have l := theta_mono (empty_subset (A ∩ B))
  rw [show theta ∅=0 by simp [theta]] at l
  exact (le_add_of_nonneg_right l).trans_eq h

theorem round_up (N K : ℕ) :
    ∃ R : ℕ, K≤ R ∧ N≤ R^16 ∧ R^16≤65536*N+K^16 := by
  by_cases h : N≤ K^16
  · exact ⟨K,le_rfl,h,by omega⟩
  have e : ∃ r : ℕ, N≤ r^16 := ⟨N,Nat.le_self_pow (by decide) _⟩
  let r := Nat.find e
  have u : N≤ r^16 := Nat.find_spec e
  have v : K< r := lt_of_not_ge fun i => h (u.trans (Nat.pow_le_pow_left i _))
  have j : (r-1)^16< N := lt_of_not_ge (Nat.find_min e (show r-1< r by omega))
  refine ⟨r,v.le,u,?_⟩
  by_cases m : r=1
  · rw [m,one_pow]
    omega
  have i := Nat.pow_le_pow_left (show r≤2*(r-1) by omega) 16
  rw [mul_pow] at i
  norm_num at i
  omega

theorem power_density {A : Finset (ZMod q)} (h : ∀ a ∈ A, IsUnit a)
    (b : 0≤ C) (v : ∀ᶠ R : ℕ in atTop, theta (pick A (R^16)) ≤ C*(R:ℝ)^16 + D) :
    density A ≤ C*65536 := by
  obtain ⟨K,k⟩ := eventually_atTop.mp v
  apply density_le (D:=C*(K:ℝ)^16 + D) h (by positivity)
  intro N
  obtain ⟨R,r,u,i⟩ := round_up N K
  have t : pick A N ⊆ pick A (R^16) :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl u)
  have w : (R:ℝ)^16 ≤ 65536*N+(K:ℝ)^16 := by exact_mod_cast i
  refine (theta_mono t).trans ((k R r).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left w b]

#print axioms power_density

end

end ThreeCubesResearch.Sieve
