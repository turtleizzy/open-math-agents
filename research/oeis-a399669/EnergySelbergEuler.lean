import Mathlib

namespace A399669.EnergySelberg
open Finset Real

/-- The prime logarithmic moment is bounded by counting multiples of each
prime and using that the product of the distinct prime divisors divides n. -/
theorem prime_log_moment (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ p ∈ Y.primesLE,log p/(p:ℝ) ≤ 2*log Y := by
  have hJ (n : ℕ) (hn : n∈Ioc 0 Y) : (Y.primesLE.filter (· ∣ n))=n.primeFactors := by
    obtain ⟨hn0,hnY⟩ := mem_Ioc.1 hn
    ext p
    rw [mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2,h.2,hn0.ne'⟩,fun h => ⟨⟨(Nat.le_of_dvd hn0 h.2.1).trans hnY,h.1⟩,h.2.1⟩⟩
  have hval (n : ℕ) (hn : n∈Ioc 0 Y) : (∑ p∈Y.primesLE,if p ∣ n then log p else 0) ≤ log Y := by
    have hn0 := (mem_Ioc.1 hn).1
    rw [←sum_filter,hJ n hn,←Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    have hp0 := prod_pos (s:=n.primeFactors) (f:=fun p => p) (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    rw [←Nat.cast_prod]
    apply log_le_log (by exact_mod_cast hp0)
    exact_mod_cast (Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)).trans (mem_Ioc.1 hn).2
  have hw : (∑ p∈Y.primesLE,((Y/p:ℕ):ℝ)*log p) ≤ Y*log Y := by
    calc
      _ = ∑ p∈Y.primesLE,∑ n∈Ioc 0 Y,if p ∣ n then log p else 0 := sum_congr rfl fun p _ => by
        rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
      _ = ∑ n∈Ioc 0 Y,∑ p∈Y.primesLE,if p ∣ n then log p else 0 := sum_comm
      _ ≤ ∑ _∈Ioc 0 Y,log Y := sum_le_sum hval
      _ = _ := by simp
  have hYpos : 0<(Y:ℝ) := by exact_mod_cast hY
  apply le_of_mul_le_mul_left (a:=(Y:ℝ)) _ hYpos
  rw [mul_sum]
  calc
    _ ≤ ∑ p∈Y.primesLE,2*(((Y/p:ℕ):ℝ)*log p) := sum_le_sum fun p hp => by
      obtain ⟨hpY,pl⟩ := Nat.mem_primesLE.1 hp
      have hdiv := Nat.div_add_mod Y p
      have hrem := Nat.mod_lt Y pl.pos
      have hq := Nat.le_mul_of_pos_right p (Nat.div_pos hpY pl.pos)
      have hle : Y ≤ 2*((Y/p)*p) := by nlinarith
      have hp0 : 0<(p:ℝ) := by exact_mod_cast pl.pos
      have hle' : (Y:ℝ)≤2*((Y/p:ℕ):ℝ)*p := by exact_mod_cast (by nlinarith : Y ≤ 2*(Y/p)*p)
      have hh := (div_le_iff₀ hp0).2 hle'
      calc
        (Y:ℝ)*(log p/p) = (Y/p:ℝ)*log p := by ring
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hh (log_nonneg (x:=(p:ℝ)) (by exact_mod_cast pl.one_le))]
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := by linarith

private noncomputable def squareSeries : ℝ := ∑' n : ℕ, ((n:ℝ)^2)⁻¹

private lemma squareSeries_bounds (S : Finset ℕ) : ∑ n∈S,((n:ℝ)^2)⁻¹ ≤ squareSeries :=
  (Real.summable_nat_pow_inv.2 (by decide : 1<2)).sum_le_tsum _ (fun _ _ => by positivity)

/-- A harmonic sum is bounded by the squarefree Euler product times the
convergent reciprocal-square series. -/
private lemma harmonic_product (Y : ℕ) :
    log ((Y:ℝ)+1) ≤ (∏p∈Y.primesLE,(1+(p:ℝ)⁻¹))*squareSeries := by
  let P := Y.primesLE
  let U := (range (Y.sqrt+1)).erase 0
  let f (z : Finset ℕ × ℕ) := z.2^2*z.1.prod id
  have hsub : Icc 1 Y ⊆ (P.powerset ×ˢ U).image f := by
    have hr : (Y+1).primesBelow=P := by rw [Nat.primesBelow_eq_primesLE_sub_one];rfl
    intro n hn
    have hx := Nat.smoothNumbersUpTo_subset_image Y (Y+1) (Nat.mem_smoothNumbersUpTo.2
      ⟨(mem_Icc.1 hn).2,Nat.mem_smoothNumbers_of_lt (mem_Icc.1 hn).1 (by have := (mem_Icc.1 hn).2;omega)⟩)
    simpa only [hr] using hx
  have hi := log_add_one_le_harmonic Y
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hi
  calc
    _ ≤ ∑ n∈Icc 1 Y,(n:ℝ)⁻¹ := by simpa using hi
    _ ≤ ∑ n∈(P.powerset ×ˢ U).image f,(n:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ z∈P.powerset ×ˢ U,((f z:ℕ):ℝ)⁻¹ := sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = (∑ s∈P.powerset,∏p∈s,(p:ℝ)⁻¹)*(∑ n∈U,((n:ℝ)^2)⁻¹) := by
      rw [sum_product,sum_mul]
      apply sum_congr rfl
      intro s hs
      rw [mul_sum]
      apply sum_congr rfl
      intro n hn
      simp [f,Nat.cast_prod,Finset.prod_inv_distrib,mul_comm]
    _ ≤ _ := by rw [←prod_one_add];exact mul_le_mul_of_nonneg_left (squareSeries_bounds U) (prod_nonneg fun _ _ => by positivity)

/-- The dimension-four finite Euler product grows at least as fast as log⁴ Y. -/
theorem euler_product_lower :
    ∃ c : ℝ, 0<c ∧ ∀ Y : ℕ, c*(log ((Y:ℝ)+1))^4 ≤ ∏p∈Y.primesLE,(1+4/(p:ℝ)) := by
  let K := 1+squareSeries
  have hS : 0 ≤ squareSeries := by simpa using squareSeries_bounds ∅
  have hK : 0<K := by dsimp [K];linarith
  let C := K^4*exp (11*squareSeries)
  have hC : 0<C := mul_pos (pow_pos hK 4) (exp_pos _)
  refine ⟨C⁻¹,inv_pos.2 hC,?_⟩
  intro Y
  let P := Y.primesLE
  have hn p (hp : p∈P) : 0≤(p:ℝ)⁻¹ := by positivity
  have hl p (hp : p∈P) : (p:ℝ)⁻¹≤1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.mem_primesLE.1 hp).2.one_le)
  have hlocal p (hp : p∈P) : (1+(p:ℝ)⁻¹)^4 ≤ (1+4/(p:ℝ))*exp (11*((p:ℝ)^2)⁻¹) := by
    let x := (p:ℝ)⁻¹
    have hx : 0≤x := hn p hp
    have hx' : x≤1 := hl p hp
    have hh : (1+x)^4≤(1+4*x)*(1+11*x^2) := by
      nlinarith [pow_nonneg hx 2,pow_nonneg hx 3,mul_nonneg (pow_nonneg hx 3) (sub_nonneg.2 hx')]
    rw [div_eq_mul_inv,←inv_pow]
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (11*x^2)]) (by positivity))
  have hprod := Finset.prod_le_prod (fun p (_ : p∈P) => by positivity) hlocal
  rw [Finset.prod_mul_distrib,←Real.exp_sum,←mul_sum,Finset.prod_pow] at hprod
  have hcor := exp_le_exp.2 (mul_le_mul_of_nonneg_left (squareSeries_bounds P) (by norm_num : (0:ℝ)≤11))
  have hf : 0 ≤ ∏p∈P,(1+4/(p:ℝ)) := prod_nonneg fun _ _ => by positivity
  have hb : log ((Y:ℝ)+1) ≤ (∏p∈P,(1+(p:ℝ)⁻¹))*K :=
    (harmonic_product Y).trans (mul_le_mul_of_nonneg_left (by dsimp [K];linarith) (prod_nonneg fun _ _ => by positivity))
  have hh := pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) Y] : 1≤(Y:ℝ)+1)) hb 4
  rw [mul_pow] at hh
  apply (inv_mul_le_iff₀ hC).2
  dsimp [C]
  nlinarith [mul_le_mul_of_nonneg_right (hprod.trans (mul_le_mul_of_nonneg_left hcor hf)) (pow_nonneg hK.le 4)]


/-- Lowering a nonnegative local weight by at most C/p² costs a bounded
factor in every finite Euler product. -/
theorem euler_product_perturbation (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0<B ∧ ∀ (P : Finset ℕ) (w : ℕ → ℝ),
      (∀ p∈P,0 ≤ w p) → (∀ p∈P,4/(p:ℝ)-C/(p:ℝ)^2 ≤ w p) →
      (∏p∈P,(1+4/(p:ℝ))) ≤ (∏p∈P,(1+w p))*B := by
  refine ⟨exp (C*squareSeries),exp_pos _,?_⟩
  intro P w hw hlow
  have hf p (hp : p∈P) : 1+4/(p:ℝ) ≤ (1+w p)*exp (C*((p:ℝ)^2)⁻¹) := by
    have hx := hlow p hp
    rw [div_eq_mul_inv C] at hx
    have ht : 0 ≤ C*((p:ℝ)^2)⁻¹ := by positivity
    have hb : 1+4/(p:ℝ) ≤ (1+w p)*(1+C*((p:ℝ)^2)⁻¹) := by
      nlinarith [mul_nonneg (hw p hp) ht]
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (C*((p:ℝ)^2)⁻¹)])
      (by linarith [hw p hp]))
  have hprod := Finset.prod_le_prod (fun p (_ : p∈P) => by positivity) hf
  rw [prod_mul_distrib,←Real.exp_sum,←mul_sum] at hprod
  exact hprod.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2
    (mul_le_mul_of_nonneg_left (squareSeries_bounds P) hC)) (prod_nonneg fun p hp => by linarith [hw p hp]))

end A399669.EnergySelberg
#print axioms A399669.EnergySelberg.prime_log_moment
#print axioms A399669.EnergySelberg.euler_product_lower
