import BaseAbsolute

/-! The absolute square-root moment of the fixed-base kernel. -/
namespace OMA.GoldbachMainTerm
open Finset

private noncomputable def weighted (r : ℕ) := ‖tailKernel 2 r‖ * Real.sqrt r
private noncomputable def excess (p : ℕ) := |tailFactor 2 p| / (Real.sqrt p - 1)
private noncomputable def major (p : ℕ) := (8:ℝ) * ((p:ℝ)^(3/2:ℝ))⁻¹

private theorem local_weighted {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => weighted (p^k)) (1+excess p) := by
  have hpp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : (1:ℝ) < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hp.one_lt)
  have hp0 : (0:ℝ)<p := by linarith
  have hs0 : 0 < Real.sqrt p := by linarith
  have hz := Real.sq_sqrt hp0.le
  have hgeo := hasSum_geometric_of_lt_one (inv_nonneg.mpr hs0.le) ((inv_lt_one₀ hs0).mpr hs)
  have heq : (p:ℝ)⁻¹ * Real.sqrt p = (Real.sqrt p)⁻¹ := by
    field_simp
    nlinarith
  have hpows (a : ℕ) : Real.sqrt ((p^a : ℕ):ℝ) = (Real.sqrt p)^a := by
    rw [Nat.cast_pow,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.rpow_pow_comm hp0.le]
  have ht : HasSum (fun k : ℕ => weighted (p^(k+1)))
      ((|tailFactor 2 p| * (Real.sqrt p)⁻¹)*(1-(Real.sqrt p)⁻¹)⁻¹) := by
    apply (hgeo.mul_left (|tailFactor 2 p| * (Real.sqrt p)⁻¹)).congr_fun
    intro k
    rw [weighted,hpows,tailKernel_prime_power _ hp,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (by positivity : 0≤(p:ℝ)⁻¹^(k+1))]
    calc
      _ = |tailFactor 2 p| * ((p:ℝ)⁻¹ * Real.sqrt p)^(k+1) := by rw [mul_pow]; ring
      _ = _ := by rw [heq,pow_succ]; ring
  rw [← hasSum_nat_add_iff' 1]
  convert ht using 1 <;> try rfl
  simp only [sum_range_one,pow_zero,weighted,(tailKernel_mult _).1,norm_one,Nat.cast_one,Real.sqrt_one,
    one_mul,add_sub_cancel_left,excess]
  field_simp

private theorem bound_excess {p : ℕ} (hp : p.Prime) : excess p ≤ major p := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ)<p := by linarith
  have hs : (4/3:ℝ) ≤ Real.sqrt p := (Real.le_sqrt (by norm_num) hp0.le).mpr (by linarith)
  have hs0 : 0 < Real.sqrt p-1 := by linarith
  have hc : |tailFactor 2 p| ≤ 2/(p:ℝ) := by
    by_cases h : p ∣ 2
    · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      subst p
      norm_num [tailFactor]
    · simp only [tailFactor,h,if_false,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,abs_neg,
        abs_of_nonneg (inv_nonneg.mpr (by linarith : 0≤(p:ℝ)-1))]
      rw [inv_eq_one_div,div_le_div_iff₀ (by linarith) hp0]
      linarith
  have hpow : (p:ℝ)^(3/2:ℝ) = (p:ℝ)*Real.sqrt p := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hp0,Real.rpow_one,Real.sqrt_eq_rpow]
  rw [excess,major,hpow,mul_inv_rev,div_le_iff₀ hs0]
  refine hc.trans ?_
  have hsp : 0<Real.sqrt p := by linarith
  field_simp
  nlinarith

theorem base_kernel_sqrt_summable : Summable (fun r : ℕ => ‖tailKernel 2 r‖ * Real.sqrt r) := by
  have hone : weighted 1 = 1 := by simp [weighted,(tailKernel_mult 2).1]
  have hmul {a b : ℕ} (h : a.Coprime b) : weighted (a*b)=weighted a*weighted b := by
    simp only [weighted,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),(tailKernel_mult 2).2 h,norm_mul]
    ring
  have hf (r : ℕ) : 0 ≤ weighted r := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hgeo {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖weighted (p^k)‖) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hf _)] using (local_weighted hp).summable
  have hmaj : Summable major := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ)<3/2)).mul_left 8
  have hm (p : ℕ) : 0 ≤ major p := by unfold major; positivity
  apply summable_of_sum_range_le (c:=Real.exp (∑' p, major p)) hf
  intro N
  let S := (N+3).smoothNumbers
  have data := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hone (@hmul) (@hgeo) (N+3)).2
  have hh : HasSum (S.indicator weighted) (∏ p ∈ (N+3).primesBelow, (1+excess p)) := by
    rw [← hasSum_subtype_iff_indicator]
    have he : (∏ p ∈ (N+3).primesBelow, ∑' k : ℕ, weighted (p^k)) = ∏ p ∈ (N+3).primesBelow, (1+excess p) :=
      prod_congr rfl (fun p hp => (local_weighted (Nat.prime_of_mem_primesBelow hp)).tsum_eq)
    rw [← he]
    exact data
  have hle := sum_le_hasSum (range N) (fun x _ => Set.indicator_nonneg (fun m _ => hf m) x) hh
  calc
    _ = ∑ i ∈ range N, S.indicator weighted i := by
      apply sum_congr rfl
      intro i hi
      by_cases hz : i=0
      · subst i
        simp [weighted,Set.indicator,ArithmeticFunction.map_zero]
      · have hmem : i ∈ S := Nat.mem_smoothNumbers_of_lt (by omega) ((mem_range.mp hi).trans (by omega))
        rw [Set.indicator_of_mem hmem]
    _ ≤ _ := hle
    _ ≤ ∏ p ∈ (N+3).primesBelow, (1+major p) := by
      apply prod_le_prod
      · intro p hp
        exact (local_weighted (Nat.prime_of_mem_primesBelow hp)).nonneg (fun k => hf _)
      · intro p hp
        linarith [bound_excess (Nat.prime_of_mem_primesBelow hp)]
    _ ≤ _ := Real.prod_one_add_le_exp_sum _ hm
    _ ≤ _ := Real.exp_le_exp.mpr (hmaj.sum_le_tsum _ (fun p _ => hm p))

theorem base_kernel_log_summable : Summable (fun r : ℕ => |tailKernel 2 r| * (1+Real.log r)) := by
  apply Summable.of_nonneg_of_le (f:=fun r : ℕ => ‖tailKernel 2 r‖ + 2*(‖tailKernel 2 r‖ * Real.sqrt r))
  · intro r
    have hlog : 0 ≤ Real.log r := by
      by_cases hr : r=0
      · simp [hr]
      · exact Real.log_nonneg (by exact_mod_cast (show 1≤r by omega))
    positivity
  · intro r
    have h := Real.log_le_rpow_div (Nat.cast_nonneg r) (by norm_num : (0:ℝ)<1/2)
    rw [← Real.sqrt_eq_rpow] at h
    rw [Real.norm_eq_abs]
    nlinarith [mul_nonneg (abs_nonneg (tailKernel 2 r)) (show 0≤2*Real.sqrt r-Real.log r by linarith)]
  · exact base_kernel_abs_summable.add (base_kernel_sqrt_summable.mul_left 2)

#print axioms base_kernel_sqrt_summable
#print axioms base_kernel_log_summable
end OMA.GoldbachMainTerm
