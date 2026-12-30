import Dec30CubeDetectEstimate

/-! Comparison of a logarithmic coefficient with prime mass at sixteenth powers. -/
namespace ThreeCubesResearch.CubeDetect

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open Sieve
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {C H : ℝ}

open ArithmeticFunction ArithmeticFunction.vonMangoldt

theorem Rate.le (r : Rate A w) (b : 0≤ C)
    (v : ∀ N, theta (select A N)≤ C*N+H) : w*Real.log 2≤ C := by
  have t : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.sub_const (1:ℝ) : Tendsto (fun x : ℝ => x-1) (𝓝 1) (𝓝 (1-1))))
  have z : Tendsto (fun x => C*((x-1)*Sieve.zeta x)+(x-1)*H) (𝓝[>] 1) (𝓝 C) := by
    simpa only [mul_one,zero_mul,add_zero,Sieve.zeta] using
      (tendsto_sub_mul_tsum_nat_rpow.const_mul C).add (t.mul_const H)
  apply le_of_tendsto_of_tendsto r.difference z
  filter_upwards [self_mem_nhdsWithin] with s h
  exact (value_upper b v h).trans_eq (by ring)

theorem Rate.power_le (r : Rate A w) (b : 0≤ C)
    (v : ∀ᶠ R : ℕ in atTop, theta (select A (R^16))≤ C*(R:ℝ)^16) :
    w*Real.log 2≤ C*65536 := by
  obtain ⟨K,k⟩ := eventually_atTop.mp v
  apply r.le (H:=C*(K:ℝ)^16) (by positivity)
  intro N
  obtain ⟨R,g,u,i⟩ := round_up N K
  have t : select A N ⊆ select A (R^16) :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl u)
  have l : (R:ℝ)^16 ≤ 65536*N+(K:ℝ)^16 := by exact_mod_cast i
  refine (theta_mono t).trans ((k R g).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left l b]

#print axioms Rate.power_le
end

end ThreeCubesResearch.CubeDetect
