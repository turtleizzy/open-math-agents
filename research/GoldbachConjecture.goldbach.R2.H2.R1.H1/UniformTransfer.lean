import UniformKernel
import MainFiniteWeights
import ConvolutionProject

/-! A pointwise and asymptotic transfer from the fixed base modulus 2 to
every even input, with the input-dependent divisor cutoff of the catalogue. -/
namespace OMA.GoldbachMainTerm
open Finset Filter
open scoped Topology

private theorem large_ratio {D r : ℕ} (h : D ≤ r*r) :
    Real.sqrt (Real.sqrt D) ≤ Real.sqrt r := by
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_iff.mpr
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast (by simpa [pow_two] using h : D ≤ r^2)⟩

/-- The fixed-cutoff two-part comparison. Errors at the large indices are paid
for by the square-root moment, independently of the sizes of the prime factors of n. -/
theorem uniform_tail_bound {n D X : ℕ} {c C M : ℝ} (hn : 0 < n) (he : Even n)
    (hD : 0 < D) (hX : X*X ≤ D) (hc : 0 < c) (hC : 0 ≤ C)
    (hf : ∀ x : ℕ, X ≤ x → c ≤ mainTerm 2 x - |Real.log x * coefficientSum 2 x|)
    (hbounded : ∀ x : ℕ, |mainTerm 2 x| ≤ C ∧ |coefficientSum 2 x| ≤ C)
    (hM : HasSum (fun r : ℕ => extraKernel 2 n r * Real.sqrt r) M) :
    c - ((c+C*(1+Real.log D))/Real.sqrt (Real.sqrt D))*M ≤ mainTerm n D := by
  let g := extraKernel 2 n
  let v (r : ℕ) := mainTerm 2 (D/r) - Real.log r * coefficientSum 2 (D/r)
  let T := Real.sqrt (Real.sqrt D)
  let E := c+C*(1+Real.log D)
  have hDp : (0:ℝ) < D := by exact_mod_cast hD
  have hDl : 0 ≤ Real.log (D:ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have hEp : 0 ≤ E := by dsimp [E]; positivity
  have hTp : 0 < T := by dsimp [T]; positivity
  have hsum : HasSum (fun r : ℕ => g r*v r) (mainTerm n D) := by
    rw [mainTerm_convolution (even_iff_two_dvd.mp he)]
    apply hasSum_sum_of_ne_finset_zero
    intro r hr
    by_cases h0 : r = 0
    · subst r; simp [g]
    · have : D < r := by simpa [mem_Ioc,show 0<r by omega] using hr
      simp [v,Nat.div_eq_of_lt this,mainTerm,coefficientSum]
  let H := ∏ p ∈ extraPrimes 2 n, (1-(p.totient:ℝ)⁻¹)⁻¹
  have hH : HasSum g H := hasSum_extraKernel hn.ne' (fun p hp => by
    obtain ⟨hpp,_,hn2⟩ := (extraPrimes_mem hn.ne').mp hp
    rw [Nat.totient_prime hpp]
    have hp3 : 3 ≤ p := by
      by_contra! bad
      have heq : p = 2 := by have := hpp.two_le; omega
      subst p
      exact hn2 (dvd_refl 2)
    omega)
  have hpos (r : ℕ) : 0 ≤ g r := extraKernel_nonneg _ _ _
  have h1 : 1 ≤ H := by
    have hu : g 1=1 := (primeWeight_mult (extraWeight 2 n)).1
    have hh := hH.summable.sum_le_tsum ({1}:Finset ℕ) (fun r _ => hpos r)
    simpa [hu,hH.tsum_eq] using hh
  have hp : ∀ r : ℕ, 0 < r → c-(E/T)*Real.sqrt r ≤ v r := by
    intro r hr
    have hrp : (0:ℝ) < r := by exact_mod_cast hr
    by_cases hs : r*r ≤ D
    · have hrx : r ≤ D/r := (Nat.le_div_iff_mul_le hr).mpr hs
      have hXx : X ≤ D/r := by
        by_cases h : X ≤ r
        · omega
        · apply (Nat.le_div_iff_mul_le hr).mpr
          exact (Nat.mul_le_mul_left X (by omega)).trans hX
      have hlr := Real.log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast hr)
      have hlog := Real.log_le_log hrp (show (r:ℝ) ≤ (D/r:ℕ) by exact_mod_cast hrx)
      have ha : Real.log r * coefficientSum 2 (D/r) ≤ |Real.log (D/r:ℕ) * coefficientSum 2 (D/r)| := by
        rw [abs_mul,abs_of_nonneg (hlr.trans hlog)]
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) hlr).trans
          (mul_le_mul_of_nonneg_right hlog (abs_nonneg _))
      have hsub : 0 ≤ E/T*Real.sqrt r := by positivity
      dsimp [v]
      linarith [hf _ hXx]
    · have ht : T ≤ Real.sqrt r := large_ratio (by omega)
      have hcost : E ≤ (E/T)*Real.sqrt r := by
        calc
          E = E/T*T := (div_mul_cancel₀ _ hTp.ne').symm
          _ ≤ _ := by gcongr
      by_cases hrd : r ≤ D
      · have hlr := Real.log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast hr)
        have hlog := Real.log_le_log hrp (show (r:ℝ) ≤ D by exact_mod_cast hrd)
        obtain ⟨ha,hb⟩ := hbounded (D/r)
        have hmul : Real.log r * coefficientSum 2 (D/r) ≤ Real.log D*C :=
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hlr).trans (mul_le_mul_of_nonneg_right hlog hC)
        have hlow := (abs_le.mp ha).1
        dsimp [E,v] at *
        linarith
      · have hv : v r=0 := by simp [v,Nat.div_eq_of_lt (by omega : D<r),mainTerm,coefficientSum]
        rw [hv]
        dsimp [E] at hcost
        nlinarith [mul_nonneg hC (show 0 ≤ 1+Real.log (D:ℝ) by linarith)]
  have Hle : H*c-(E/T)*M ≤ mainTerm n D := by
    apply hasSum_le _ ((hH.mul_right c).sub (hM.mul_left (E/T))) hsum
    intro r
    by_cases hr : r=0
    · subst r; simp [g]
    · have hh := mul_le_mul_of_nonneg_left (hp r (by omega)) (hpos r)
      change g r*c - E/T*(g r*Real.sqrt r) ≤ g r*v r
      linarith only [show g r*(c-E/T*Real.sqrt r)=g r*c-E/T*(g r*Real.sqrt r) by ring,hh]
  change c-(E/T)*M ≤ _
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) hc.le]

theorem mainCut_tendsto : Tendsto mainCut atTop atTop := by
  apply tendsto_atTop.2
  intro K
  filter_upwards [eventually_ge_atTop ((K+1)^8+1)] with n hn
  have hh := cutoff_controls_input (by omega : 0<n)
  change n^3 < (mainCut n+1)^8 at hh
  by_contra! bad
  have hp : (mainCut n+1)^8 ≤ (K+1)^8 := by gcongr
  have hn3 : n ≤ n^3 := Nat.le_self_pow (by decide) _
  omega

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

/-- It suffices to settle the two scalar limits at the single fixed base 2.
The conclusion is uniform across the prime factors of all even inputs. -/
theorem eventual_mainTerm_of_base {G : ℝ} (hG : 1 < G)
    (hF : Tendsto (mainTerm 2) atTop (𝓝 G))
    (hA : Tendsto (fun x : ℕ => Real.log x * coefficientSum 2 x) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, Even n → 1 < mainTerm n (mainCut n) := by
  let c := (1+G)/2
  have hc : 1<c := by dsimp [c]; linarith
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
  have herr := (uniform_error_vanishes c C K).eventually (eventually_lt_nhds (show (0:ℝ)<c-1 by linarith))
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
  have hh : 0 ≤ c+C*(1+Real.log R) := by have := Real.log_nonneg hR; positivity
  change (c+C*(1+Real.log R))/R^(1/8:ℝ)*(2*K) < c-1 at heps
  change c - ((c+C*(1+Real.log R))/Real.sqrt (Real.sqrt R))*M ≤ _ at hbase
  have hu : M ≤ K*(2*R^(1/8:ℝ)) := hub.trans (mul_le_mul_of_nonneg_left (input_rpow_bound hn hD) (by positivity))
  have hpow : 0 < R^(1/8:ℝ) := Real.rpow_pos_of_pos hRp _
  rw [hs] at hbase
  have hcost := mul_le_mul_of_nonneg_left hu (div_nonneg hh (sq_nonneg (R^(1/8:ℝ))))
  have hid : ((c+C*(1+Real.log R))/(R^(1/8:ℝ))^2) * (K*(2*R^(1/8:ℝ))) =
      (c+C*(1+Real.log R))/R^(1/8:ℝ)*(2*K) := by field_simp
  rw [hid] at hcost
  linarith

set_option linter.style.existsImplication false in
/-- At the catalogue's literal type the two scalar limits leave one finite interval. -/
theorem project_H1_of_base_and_finite {G : ℝ} (hG : 1 < G)
    (hF : Tendsto (mainTerm 2) atTop (𝓝 G))
    (hA : Tendsto (fun x : ℕ => Real.log x * coefficientSum 2 x) atTop (𝓝 0)) :
    ∃ N : ℕ, (∀ n : ℕ, 50000 < n → n ≤ N → Even n → 1 < mainTerm n (mainCut n)) →
      OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_mainTerm_of_base hG hF hA)
  refine ⟨N, fun hf => project_H1_iff_mainTerm.mpr ?_⟩
  intro n hn he
  by_cases h : n ≤ N
  · exact hf n hn h he
  · exact hN n (by omega) he

#print axioms project_H1_of_base_and_finite
#print axioms eventual_mainTerm_of_base
#print axioms uniform_tail_bound
end OMA.GoldbachMainTerm
