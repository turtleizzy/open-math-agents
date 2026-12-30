import Dec30CubeDetectDifference

/-! A Chebyshev bound for any selected primes controls the difference of their prime series. -/
namespace ThreeCubesResearch.CubeDetect

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open Sieve
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {C H : ℝ}

def select (A : ℕ → Prop) (N : ℕ) := (Icc 1 N).filter A

theorem picked (A : ℕ → Prop) (N : ℕ) :
    ∑ i ∈ range N, flag A (i+1)*Real.log ((i+1:ℕ):ℝ)=theta (select A N) := by
  rw [theta,select,sum_filter]
  refine sum_bij (fun x _ => x+1) ?_ ?_ ?_ ?_
  · intro i h
    exact mem_Icc.mpr ⟨by omega,mem_range.mp h⟩
  · intro i _ j _ h
    omega
  · rintro (_|j) hj
    · simp at hj
    exact ⟨j,mem_range.mpr (mem_Icc.mp hj).2,rfl⟩
  intro i _
  simp [flag]

theorem value_upper (b : 0≤ C) (v : ∀ N, theta (select A N)≤ C*N+H) (h : 1< s) :
    value (flag A) s-value (flag A) (next s) ≤ (s-1)*(C*zeta s+H) := by
  let f (p : ℕ) (t : ℝ) := flag A p * (p:ℝ)^(-t)
  have k : Summable (fun p => f p s-f p (next s)) :=
    (flag_sum A h).sub (flag_sum A (next_gt h))
  have e : value (flag A) s-value (flag A) (next s) =
      ∑' p : ℕ, (f p s-f p (next s)) :=
    ((flag_sum A h).tsum_sub (flag_sum A (next_gt h))).symm
  rw [e,k.tsum_eq_zero_add]
  have a : f 0 s-f 0 (next s)=0 := by
    have l := next_gt h
    simp [f,Real.zero_rpow (by linarith : -s≠0),Real.zero_rpow (by linarith : -next s≠0)]
  rw [a,zero_add]
  refine ((summable_nat_add_iff 1).mpr k).tsum_le_of_sum_range_le ?_
  intro N
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (partial_dirichlet (F:=fun i => flag A i*Real.log i) b
      (fun n => (picked A n).le.trans (v n)) h N) (sub_nonneg.mpr h.le))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  by_cases j : A (i+1)
  · simpa [flag,j,f] using term_upper (show 0<((i+1:ℕ):ℝ) by positivity) s
  simp [flag,j,f]

#print axioms value_upper
end

end ThreeCubesResearch.CubeDetect
