import BaseEuler

/-! Absolute convergence of the fixed-base kernel and its unconditional mass bound. -/
namespace OMA.GoldbachMainTerm
open Finset

private noncomputable def absFactor (p : ℕ) : ℝ := if p=2 then 2 else 1+(1/((p:ℝ)-1))^2

private theorem abs_local {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => ‖tailKernel 2 (p^k)‖) (absFactor p) := by
  have hpp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hz : (0:ℝ) < p := by linarith
  have hgeo := hasSum_geometric_of_lt_one (inv_nonneg.mpr hz.le) ((inv_lt_one₀ hz).mpr hpp)
  have ht : HasSum (fun k : ℕ => ‖tailKernel 2 (p^(k+1))‖)
      ((|tailFactor 2 p| *(p:ℝ)⁻¹)*(1-(p:ℝ)⁻¹)⁻¹) := by
    apply (hgeo.mul_left (|tailFactor 2 p| *(p:ℝ)⁻¹)).congr_fun
    intro k
    rw [tailKernel_prime_power _ hp,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤(p:ℝ)⁻¹^(k+1)),pow_succ]
    ring
  rw [← hasSum_nat_add_iff' 1]
  convert ht using 1 <;> try rfl
  simp only [sum_range_one,pow_zero,(tailKernel_mult _).1,norm_one]
  by_cases he : p=2
  · subst p
    norm_num [tailFactor,absFactor]
  · have hnd : ¬p ∣ 2 := fun hd => he ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    simp only [absFactor,he,if_false,tailFactor,hnd,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,abs_neg,
      abs_of_nonneg (inv_nonneg.mpr (by linarith : 0≤(p:ℝ)-1))]
    field_simp
    ring

private theorem abs_product_bound (N : ℕ) : ∏ p ∈ (N+3).primesBelow,absFactor p ≤ 4 := by
  let T := (N+3).primesBelow.erase 2
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ 3 ≤ p := by
    have hne := (mem_erase.mp hp).1
    have hpr := Nat.prime_of_mem_primesBelow (mem_erase.mp hp).2
    exact ⟨hpr,by have := hpr.two_le; omega⟩
  have hpos (p : ℕ) (hp : p ∈ T) : 0 ≤ absFactor p := by
    simp only [absFactor,if_neg (mem_erase.mp hp).1]; positivity
  have hopp (p : ℕ) (hp : p ∈ T) : 0 ≤ oddFactor p := by
    have h := (hT p hp).2
    have h' : (3:ℝ) ≤ p := by exact_mod_cast h
    have ha : 0 ≤ 1/((p:ℝ)-1) := by apply div_nonneg <;> linarith
    have hb : 1/((p:ℝ)-1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    unfold oddFactor
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)]
  have one (p : ℕ) (hp : p∈T) : absFactor p * oddFactor p ≤ 1 := by
    simp only [absFactor,if_neg (mem_erase.mp hp).1,oddFactor]
    nlinarith [sq_nonneg ((1/((p:ℝ)-1))^2)]
  have hmul : (∏ p ∈ T, absFactor p)*(∏ p ∈ T, oddFactor p) ≤ 1 := by
    rw [← prod_mul_distrib]
    exact prod_le_one (fun p hp => mul_nonneg (hpos p hp) (hopp p hp)) one
  have hlo := finite_odd_euler_lower T hT
  have hn := prod_nonneg hpos
  have htwo : 2 ∈ (N+3).primesBelow := Nat.mem_primesBelow.mpr ⟨by omega,Nat.prime_two⟩
  rw [← mul_prod_erase _ _ htwo]
  change absFactor 2 * (∏ p ∈ T,absFactor p) ≤ 4
  have h2 : absFactor 2=2 := by norm_num [absFactor]
  rw [h2]
  nlinarith [mul_nonneg hn (show 0 ≤ (∏ p ∈ T, oddFactor p) - 1/2 by linarith)]

theorem base_kernel_abs_summable : Summable (fun r : ℕ => ‖tailKernel 2 r‖) := by
  let f (r : ℕ) := ‖tailKernel 2 r‖
  have hone : f 1 = 1 := by simp [f,(tailKernel_mult 2).1]
  have hmul {a b : ℕ} (h : a.Coprime b) : f (a*b)=f a*f b := by simp [f,(tailKernel_mult 2).2 h]
  have hgeo {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖f (p^k)‖) := by
    simpa only [f,norm_norm] using (abs_local hp).summable
  apply summable_of_sum_range_le (c:=4) (fun _ => norm_nonneg _)
  intro N
  let S := (N+3).smoothNumbers
  have data := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hone (@hmul) (@hgeo) (N+3)).2
  have hh : HasSum (S.indicator f) (∏ p ∈ (N+3).primesBelow, absFactor p) := by
    rw [← hasSum_subtype_iff_indicator]
    have he : (∏ p ∈ (N+3).primesBelow, ∑' k : ℕ, f (p^k)) = ∏ p ∈ (N+3).primesBelow, absFactor p :=
      prod_congr rfl (fun p hp => (abs_local (Nat.prime_of_mem_primesBelow hp)).tsum_eq)
    rw [← he]
    exact data
  have hle := sum_le_hasSum (range N) (fun x _ => Set.indicator_nonneg (fun m _ => norm_nonneg (tailKernel 2 m)) x) hh
  refine le_trans (le_of_eq ?_) (hle.trans (abs_product_bound N))
  apply sum_congr rfl
  intro i hi
  by_cases hzero : i=0
  · subst i
    simp [Set.indicator,ArithmeticFunction.map_zero]
  · have hmem : i ∈ S := Nat.mem_smoothNumbers_of_lt (by omega) ((mem_range.mp hi).trans (by omega))
    rw [Set.indicator_of_mem hmem]

/-- The fixed-base Euler mass exceeds 1 by at least 1/8. -/
theorem base_kernel_mass_margin : (9/8:ℝ) ≤ ∑' r : ℕ, tailKernel 2 r :=
  base_kernel_total_lower base_kernel_abs_summable

#print axioms base_kernel_abs_summable
#print axioms base_kernel_mass_margin
end OMA.GoldbachMainTerm
