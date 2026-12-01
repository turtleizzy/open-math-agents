import MainTermAsymptotic

/-! The fixed-base mass is the sharp asymptotic lower constant over even
inputs. The lower bound is uniform and powers of two attain the limiting
value. -/
namespace OMA.GoldbachMainTerm
open Finset Filter
open scoped Topology

private theorem input_rpow_bound {n : ℕ} (hn : 0<n) (hD : 1 ≤ mainCut n) :
    (n:ℝ)^(1/32:ℝ) ≤ 2*(mainCut n:ℝ)^(1/8:ℝ) := by
  let D := mainCut n
  have h0 := cutoff_controls_input hn
  change n^3 < (D+1)^8 at h0
  have hle : n ≤ (2*D)^4 := by
    by_contra! h
    have hh : ((2*D)^4)^3 ≤ n^3 := by gcongr
    have h1 : D+1 ≤ 2*D := by change 1 ≤ D at hD; omega
    have h2 : (D+1)^8 ≤ (2*D)^12 :=
      (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) (by decide))
    rw [← pow_mul] at hh
    change (2*D)^12 ≤ n^3 at hh
    omega
  have hr : (n:ℝ) ≤ (2*(D:ℝ))^4 := by exact_mod_cast hle
  change (n:ℝ)^(1/32:ℝ) ≤ 2*(D:ℝ)^(1/8:ℝ)
  calc
    _ ≤ ((2*(D:ℝ))^4)^(1/32:ℝ) := Real.rpow_le_rpow (by positivity) hr (by norm_num)
    _ = (2*(D:ℝ))^(1/8:ℝ) := by
      rw [← Real.rpow_natCast _ (4:ℕ), ← Real.rpow_mul (by positivity)]
      norm_num
    _ = (2:ℝ)^(1/8:ℝ)*(D:ℝ)^(1/8:ℝ) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (1/8:ℝ)≤1)).trans_eq (Real.rpow_one _)

private theorem uniform_error_vanishes (c C K : ℝ) :
    Tendsto (fun n : ℕ =>
      ((c+C*(1+Real.log (mainCut n)))/(mainCut n:ℝ)^(1/8:ℝ)) * (2*K))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (mainCut n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp mainCut_tendsto
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/8)).tendsto_div_nhds_zero.comp ht
  have hconst := (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp ht))
  have h := (((hconst.const_mul (c+C)).add (hlog.const_mul C)).mul_const (2*K))
  convert h using 2
  · simp only [Function.comp_apply, div_eq_mul_inv]
    ring
  · ring

private theorem eventual_above {a G : ℝ} (ha : 1 ≤ a) (hG : a < G)
    (hF : Tendsto (mainTerm 2) atTop (𝓝 G))
    (hA : Tendsto (fun x : ℕ => Real.log x * coefficientSum 2 x) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, Even n → a < mainTerm n (mainCut n) := by
  let c := (a+G)/2
  have hc : a<c := by dsimp [c]; linarith
  have hcG : c<G := by dsimp [c]; linarith
  have hf' := (hF.sub hA.abs).eventually (eventually_gt_nhds (show c < G-|0| by simpa using hcG))
  obtain ⟨X,hX⟩ := eventually_atTop.mp hf'
  have hlogtop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hA' : Tendsto (coefficientSum 2) atTop (𝓝 0) := by
    have h := hA.mul (tendsto_inv_atTop_zero.comp hlogtop)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hlogtop.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    simp only [Function.comp_apply] at hn ⊢
    field_simp
  have bound {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) : ∃ B, ∀ x, |f x| ≤ B := by
    have hh := (Nat.cofinite_eq_atTop.symm ▸ h.abs).bddAbove_range_of_cofinite
    obtain ⟨B,hB⟩ := hh
    exact ⟨B,fun x => hB (Set.mem_range_self x)⟩
  obtain ⟨C1,h1⟩ := bound hF
  obtain ⟨C2,h2⟩ := bound hA'
  let C := max C1 C2
  have hC : 0 ≤ C := (abs_nonneg _).trans ((h1 0).trans (le_max_left ..))
  obtain ⟨K,hK,hMom⟩ := exists_uniform_half_moment
  have herr := (uniform_error_vanishes c C K).eventually (eventually_lt_nhds (show (0:ℝ)<c-a by linarith))
  filter_upwards [eventually_ge_atTop 1,mainCut_tendsto.eventually (eventually_ge_atTop 1),
    mainCut_tendsto.eventually (eventually_ge_atTop (X*X)),herr] with n hn hD hDX heps
  intro he
  obtain ⟨M,hM,hub⟩ := hMom n hn
  have hbase := uniform_tail_bound hn he hD hDX (by linarith : 0<c) hC
    (fun x hx => (hX x hx).le) (fun x => ⟨(h1 x).trans (le_max_left ..),(h2 x).trans (le_max_right ..)⟩) hM
  let R : ℝ := mainCut n
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast hD
  have hRp : 0<R := by linarith
  have hs : Real.sqrt (Real.sqrt R) = (R^(1/8:ℝ))^2 := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hRp.le,
      ← Real.rpow_mul_natCast hRp.le]
    norm_num
  have hh : 0 ≤ c+C*(1+Real.log R) := add_nonneg (by linarith) (mul_nonneg hC (by linarith [Real.log_nonneg hR]))
  change (c+C*(1+Real.log R))/R^(1/8:ℝ)*(2*K) < c-a at heps
  change c - ((c+C*(1+Real.log R))/Real.sqrt (Real.sqrt R))*M ≤ _ at hbase
  have hu : M ≤ K*(2*R^(1/8:ℝ)) := hub.trans (mul_le_mul_of_nonneg_left (input_rpow_bound hn hD) (by positivity))
  have hpow : 0 < R^(1/8:ℝ) := Real.rpow_pos_of_pos hRp _
  rw [hs] at hbase
  have hcost := mul_le_mul_of_nonneg_left hu (div_nonneg hh (sq_nonneg (R^(1/8:ℝ))))
  have hid : ((c+C*(1+Real.log R))/(R^(1/8:ℝ))^2) * (K*(2*R^(1/8:ℝ))) =
      (c+C*(1+Real.log R))/R^(1/8:ℝ)*(2*K) := by field_simp
  rw [hid] at hcost
  linarith


/-- A lower bound uniform in all prime factors of the even argument. -/
theorem eventual_above_base_floor {a : ℝ} (ha : a < ∑' r : ℕ, tailKernel 2 r) :
    ∀ᶠ n : ℕ in atTop, Even n → a < mainTerm n (mainCut n) := by
  by_cases h : 1 ≤ a
  · exact eventual_above h ha (fixed_main_limit base_kernel_log_summable)
      (fixed_coefficient_limit base_kernel_log_summable)
  · filter_upwards [eventual_catalogue_H1] with n hn he
    exact (lt_of_not_ge h).trans (by simpa only [mainTerm_eq_project,mainCut] using hn he)

/-- The direct rational bound follows from the elementary Euler product. -/
theorem eventual_nine_eighths {a : ℝ} (ha : a < 9/8) :
    ∀ᶠ n : ℕ in atTop, Even n → a < mainTerm n (mainCut n) :=
  eventual_above_base_floor (ha.trans_le base_kernel_mass_margin)

theorem powers_two_mass_limit :
    Tendsto (fun k : ℕ => mainTerm (2^(k+1)) (mainCut (2^(k+1)))) atTop
      (𝓝 (∑' r : ℕ, tailKernel 2 r)) := by
  have hpow : Tendsto (fun k : ℕ => 2^(k+1) : ℕ → ℕ) atTop atTop := by
    exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))).comp (tendsto_add_atTop_nat 1)
  have h := (fixed_main_limit base_kernel_log_summable).comp (mainCut_tendsto.comp hpow)
  apply h.congr
  intro k
  simp only [Function.comp_apply, mainTerm_eq_project, Nat.coprime_pow_right_iff (Nat.zero_lt_succ k)]

/-- The exact liminf equals the Euler product of the signed base kernel. -/
theorem even_mainTerm_liminf :
    liminf (fun k : ℕ => mainTerm (2*k) (mainCut (2*k))) atTop = ∑' r : ℕ, tailKernel 2 r := by
  let u (k : ℕ) := mainTerm (2*k) (mainCut (2*k))
  let G := ∑' r : ℕ, tailKernel 2 r
  have htwo : Tendsto (fun k : ℕ => 2*k) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop a] with k hk using (by omega)
  have low {a : ℝ} (ha : a<G) : ∀ᶠ k : ℕ in atTop, a<u k := by
    filter_upwards [htwo.eventually (eventual_above_base_floor ha)] with k hk
    exact hk ⟨k,by omega⟩
  have hp : Tendsto (fun k : ℕ => 2^k : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hsub : Tendsto (fun k : ℕ => u (2^k)) atTop (𝓝 G) := by
    simpa only [u,G,pow_succ, mul_comm (2:ℕ)] using powers_two_mass_limit
  have high {b : ℝ} (hb : G<b) : ∃ᶠ k : ℕ in atTop, u k < b :=
    hp.frequently (hsub.eventually (eventually_lt_nhds hb)).frequently
  have hb : atTop.IsBoundedUnder (· ≥ ·) u :=
    isBoundedUnder_of_eventually_ge ((low (by dsimp [G]; linarith [base_kernel_mass_margin] : 0<G)).mono (fun _ h => h.le))
  have hc : atTop.IsCoboundedUnder (· ≥ ·) u :=
    IsCoboundedUnder.of_frequently_le ((high (show G<G+1 by linarith)).mono (fun _ h => h.le))
  exact le_antisymm ((liminf_le_iff hc hb).mpr (fun _ => high)) ((le_liminf_iff hc hb).mpr (fun _ => low))

theorem base_mass_euler_product :
    (∑' r : ℕ, tailKernel 2 r) =
      ∏' p : Nat.Primes, (if (p:ℕ)=2 then 2 else 1 - (1/((p:ℝ)-1))^2) := by
  have h := EulerProduct.eulerProduct_hasProd (tailKernel_mult 2).1
    (fun {a b} hc => (tailKernel_mult 2).2 hc) base_kernel_abs_summable ArithmeticFunction.map_zero
  exact (h.congr_fun (fun p => (base_kernel_local p.prop).tsum_eq.symm)).tprod_eq.symm

#print axioms even_mainTerm_liminf
#print axioms base_mass_euler_product
#print axioms eventual_above_base_floor
#print axioms eventual_nine_eighths
#print axioms powers_two_mass_limit
end OMA.GoldbachMainTerm
