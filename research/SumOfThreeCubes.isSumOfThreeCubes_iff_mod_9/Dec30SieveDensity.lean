import Dec30SieveClasses

/-! The leading constant of an eventual Chebyshev bound is at least the residue-class density. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter Topology
open ArithmeticFunction ArithmeticFunction.vonMangoldt
set_option maxHeartbeats 1200000

variable {C D : ℝ}

variable {q : ℕ} {s : ℝ}

def pick (A : Finset (ZMod q)) (N : ℕ) :=
  (Finset.Icc 1 N).filter (allowed A)

theorem pick_sum (A : Finset (ZMod q)) (N : ℕ) :
    ∑ n ∈ range N, pieces A (n+1) = theta (pick A N) := by
  rw [theta,pick,Finset.sum_filter]
  refine sum_bij (fun x _ => x+1) ?_ ?_ ?_ ?_
  · intro i h
    exact mem_Icc.mpr ⟨by omega,mem_range.mp h⟩
  · intro i _ j _ h
    omega
  · rintro (_|j) hj
    · simp at hj
    exact ⟨j,mem_range.mpr (mem_Icc.mp hj).2,rfl⟩
  intro x _
  exact pieces_eq _ _

theorem pick_upper {A : Finset (ZMod q)} (b : 0≤ C)
    (v : ∀ N, theta (pick A N) ≤ C*N + D) (h : 1< s) :
    ∑' n, pieces A n/(n:ℝ)^s ≤ C*zeta s+D := by
  have k := pieces_series A h
  rw [k.tsum_eq_zero_add,Nat.cast_zero,Real.zero_rpow (by linarith : s≠0),
    div_zero,zero_add]
  refine ((summable_nat_add_iff 1).mpr k).tsum_le_of_sum_range_le ?_
  exact partial_dirichlet (F:=pieces A) b (fun n => (pick_sum A n).le.trans (v n)) h

theorem density_le [NeZero q] {A : Finset (ZMod q)} (h : ∀ a ∈ A, IsUnit a)
    (b : 0≤ C) (v : ∀ N, theta (pick A N) ≤ C*N + D) : density A ≤ C := by
  obtain ⟨B,j⟩ := pieces_pole h
  have r : Tendsto (fun t : ℝ => t-1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.sub_const (1:ℝ) : Tendsto (fun t : ℝ => t-1) (𝓝 1) (𝓝 (1-1))))
  have z : Tendsto (fun t => C*((t-1)*zeta t)+(t-1)*(B+D)) (𝓝[>] 1) (𝓝 C) := by
    simpa only [mul_one,zero_mul,add_zero,zeta] using
      (tendsto_sub_mul_tsum_nat_rpow.const_mul C).add (r.mul_const (B+D))
  apply ge_of_tendsto z
  filter_upwards [Ioc_mem_nhdsGT (show (1:ℝ)<2 by norm_num)] with t ht
  have l := (j t ht).trans (pick_upper b v ht.1)
  have u := (div_le_iff₀ (sub_pos.mpr ht.1)).mp (sub_le_iff_le_add.mp l)
  linarith only [u]

#print axioms density_le

end

end ThreeCubesResearch.Sieve
