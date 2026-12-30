import Dec30QCDrawSieve

/-! From geometric tails to bounded exponential moments on any finite space. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


variable {Ω : Type} [Fintype Ω] {j N M : ℕ}

theorem exp_trunc (h : j ≤ N) :
    (2:ℝ)^j = 1 + ∑ d ∈ range N, if d < j then (2:ℝ)^d else 0 := by
  have f : (range N).filter (fun d => d < j) = range j := by
    ext d
    simp only [mem_filter,mem_range]
    omega
  rw [←sum_filter,f]
  linarith [geom_sum_mul (2:ℝ) j]

theorem exp_mean {b : Ω → ℕ}
    (t : ∀ d, 4^d*(univ.filter (fun x => d < b x)).card ≤ Fintype.card Ω) :
    ∑ x, (2:ℝ)^(b x) ≤ 3*Fintype.card Ω := by
  let n := ∑ x, b x
  have h (x : Ω) : b x ≤ n := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)
  have f (d : ℕ) : (∑ x, if d < b x then (2:ℝ)^d else 0) ≤
      (1/2:ℝ)^d*Fintype.card Ω := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have u : (4:ℝ)^d*(univ.filter (fun x => d < b x)).card ≤ Fintype.card Ω := by
      exact_mod_cast t d
    apply le_trans _ (mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ (1/2:ℝ)^d))
    rw [←mul_assoc,←mul_pow]
    norm_num [mul_comm]
  simp_rw [fun x => exp_trunc (h x)]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,sum_comm]
  apply le_trans (add_le_add le_rfl (sum_le_sum fun d _ => f d))
  rw [←sum_mul]
  have g : ∑ d ∈ range n, (1/2:ℝ)^d ≤ 2 := by
    linarith [geom_sum_mul (1/2:ℝ) n,show (0:ℝ) ≤ (1/2:ℝ)^n by positivity]
  linarith [mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) (Fintype.card Ω))]

#print axioms exp_mean

end
end ThreeCubesResearch.RN
