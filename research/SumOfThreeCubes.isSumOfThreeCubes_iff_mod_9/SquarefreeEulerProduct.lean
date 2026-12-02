import SquarefreeMertensBlocks

/-! A uniform lower bound for every large-prime portion of the cubic Euler product. -/
namespace ThreeCubesResearch.SquarefreeMertensBlocks
open Real Finset

private theorem log_factor {t : ℝ} (ht : 0≤t) (h : t≤1/2) :
    exp (-t-2*t^2)≤1-t := by
  have pos : 0<1-t := by linarith
  apply (le_log_iff_exp_le pos).mp
  apply le_trans (b:=1-(1-t)⁻¹) _ (one_sub_inv_le_log_of_pos pos)
  apply (mul_le_mul_iff_of_pos_right pos).mp
  rw [sub_mul,sub_mul,inv_mul_cancel₀ pos.ne']
  nlinarith [mul_nonneg (sq_nonneg t) (show 0≤1-2*t by linarith)]

private theorem inverse_square_sum (N : ℕ) : ∑p∈Ioc 0 N,(1:ℝ)/(p:ℝ)^2≤2 := by
  have h (n : ℕ) : (∑p∈Ioc 0 n,(1:ℝ)/(p:ℝ)^2)+2/((n:ℝ)+1)≤2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le n),Nat.cast_succ]
      have hstep : 1/((n:ℝ)+1)^2+2/((n:ℝ)+1+1) ≤ 2/((n:ℝ)+1) := by
        field_simp
        nlinarith
      linarith
  linarith [h N, show (0:ℝ)≤2/((N:ℝ)+1) by positivity]

theorem euler_lower (mertens : MertensInput) : ∃c:ℝ, 0<c ∧ ∀y:ℝ, 2≤y →
    ∀ (S : Finset ℕ), S⊆primesTo y → ∀g:ℕ→ℝ,
      (∀p∈S, 0≤g p ∧ g p≤1/2 ∧ g p≤3/(p:ℝ)) →
      c/(log y)^3 ≤ ∏p∈S,(1-g p) := by
  obtain ⟨M,C,hC,est⟩ := mertens
  refine ⟨exp (-3*(M+C/log 2)-36),exp_pos _,?_⟩
  intro y hy S hs g hg
  have lp : 0<log 2 := log_pos (by norm_num)
  have ly : 0<log y := log_pos (by linarith)
  have harmBound : (∑p∈S,(1:ℝ)/p)≤harmonic y :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  have s1 : (∑p∈S,g p)≤3*(log (log y)+M+C/log 2) := by
    have H := sum_le_sum (fun p hp => (hg p hp).2.2)
    have eq : (∑p∈S,3/(p:ℝ))=3*∑p∈S,(1:ℝ)/p := by simp [mul_sum,div_eq_mul_inv]
    rw [eq] at H
    have e := (abs_le.mp (est y hy)).2
    have d : C/log y≤C/log 2 := div_le_div_of_nonneg_left hC lp (log_le_log (by norm_num) hy)
    linarith
  have s2 : (∑p∈S,(g p)^2)≤18 := by
    have N : S⊆Ioc 0 ⌊y⌋₊ := hs.trans (filter_subset _ _)
    have sqsum := (sum_le_sum_of_subset_of_nonneg N (f:=fun p:ℕ => (1:ℝ)/(p:ℝ)^2) (fun _ _ _ => by positivity)).trans (inverse_square_sum _)
    calc _ ≤ ∑p∈S,(3/(p:ℝ))^2 := sum_le_sum (fun p hp => pow_le_pow_left₀ (hg p hp).1 (hg p hp).2.2 _)
         _ = 9*∑p∈S,(1:ℝ)/(p:ℝ)^2 := by simp [div_pow,mul_sum,div_eq_mul_inv];ring
         _ ≤ _ := by linarith
  have ex : exp (∑p∈S,(-g p-2*(g p)^2))≤∏p∈S,(1-g p) := by
    rw [Real.exp_sum]
    exact prod_le_prod (fun p _ => (exp_pos _).le) (fun p hp => log_factor (hg p hp).1 (hg p hp).2.1)
  have eq : exp (-3*(M+C/log 2)-36)/(log y)^3 = exp (-3*(M+C/log 2)-36-3*log (log y)) := by
    rw [exp_sub (-3*(M+C/log 2)-36) (3*log (log y)),
      show (3:ℝ)*log (log y)=(3:ℕ)*log (log y) by norm_num,Real.exp_nat_mul,exp_log ly]
  rw [eq]
  apply (exp_le_exp.mpr ?_).trans ex
  rw [sum_sub_distrib,sum_neg_distrib,←mul_sum]
  linarith

#print axioms euler_lower
end ThreeCubesResearch.SquarefreeMertensBlocks
