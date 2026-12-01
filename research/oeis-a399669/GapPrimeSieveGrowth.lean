import GapPrimeSieve
import GapSelbergDenominator
import GrowingHistory

/-! A uniform upper bound for prime gaps and its average over all history lengths. -/
namespace A399669.Gap
open Finset Filter Real Topology MathlibNt.SieveTheory.LiuWeight GapSelberg

private lemma error_poly (y : ℝ) (hy : 1≤y) :
    ((y^16)^2+1)^3*(y^16)^2+(y+1) ≤ 10*y^128 := by
  have h32 : 1≤y^32 := one_le_pow₀ hy
  have h128 : y≤y^128 := by simpa only [pow_one] using pow_le_pow_right₀ hy (by decide : 1≤128)
  rw [←pow_mul,show 16*2=32 by decide]
  calc
    _ ≤ (2*y^32)^3*y^32+(y^128+y^128) := by gcongr <;> linarith
    _ = _ := by ring

private lemma log_sq_le_sqrt : ∀ᶠ N : ℕ in atTop, (log (N:ℝ))^2 ≤ sqrt N := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/2)).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop (2:ℕ)] with N hN hn
  change ‖log (N:ℝ)^(2:ℝ)‖ ≤ 1*‖(N:ℝ)^(1/2:ℝ)‖ at hN
  rw [←sqrt_eq_rpow] at hN
  norm_cast at hN
  simpa [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] using hN

set_option maxRecDepth 2048 in
/-- The same constant and starting point work simultaneously for every
positive gap. The finite Euler product records its local prime factors. -/
theorem shifted_uniform :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0<h →
      ((shiftedPrimePairs h X).card:ℝ) ≤ C*gapLoss (2*h)*X/(log X)^2 := by
  obtain ⟨c,hc,hden⟩ := denominator_lower
  let Y (X : ℕ) := Nat.nthRoot 256 X
  have hY : Tendsto Y atTop atTop := tendsto_atTop.2 fun k =>
    (eventually_ge_atTop (k^256)).mono fun X hX => (Nat.le_nthRoot_iff (by decide : 256≠0)).2 hX
  refine ⟨256^2/c+10,by positivity,?_⟩
  filter_upwards [hY.eventually_ge_atTop 2,log_sq_le_sqrt,eventually_ge_atTop (2:ℕ)]
    with X h2 hlog hX
  intro h hh
  let y : ℝ := Y X
  let x : ℝ := X
  let g := gapLoss (2*h)
  let S := sieve h X (Y X)
  let D := truncatedSelbergDenominator S ((Y X)^16)
  have hy : 1≤y := by dsimp [y];exact_mod_cast (show 1≤Y X by omega)
  have hx : 1<x := by dsimp [x];exact_mod_cast (show 1<X by omega)
  have hl := log_pos hx
  have hly : 0<log (y+1) := log_pos (by linarith)
  have hg1 : 1≤g := one_le_gapLoss _
  have hg : 0<g := by linarith
  have hy256 : y^256≤x := by dsimp only [y,x,Y];exact_mod_cast (Nat.pow_nthRoot_le (a:=X) (.inl (by decide : 256≠0)))
  have hx256 : x≤(y+1)^256 := by dsimp only [y,x,Y];exact_mod_cast (Nat.lt_pow_nthRoot_add_one (by decide : 256≠0) X).le
  have hlogY : log x ≤ 256*log (y+1) := by
    simpa [Real.log_pow] using log_le_log (by linarith : 0<x) hx256
  have hD : c*(log (y+1))^2 ≤ D*g := by
    apply (div_le_iff₀ hg).1
    apply hden _ h2 (2*h) (by omega)
    intro p hp hd
    have hgood : p∈wheelPrimes h (Y X) := mem_filter.2 ⟨hp,hd⟩
    exact ⟨Finset.dvd_prod_of_mem _ hgood,two_le_prime_term h X _ p hgood⟩
  have hD0 : 0<D := truncatedSelbergDenominator_pos S (Nat.one_le_pow _ _ (by omega : 1≤Y X))
  have hmain : x/D ≤ (256^2/c)*g*x/(log x)^2 := by
    have hpow := pow_le_pow_left₀ hl.le hlogY 2
    rw [mul_pow] at hpow
    rw [div_le_div_iff₀ hD0 (by positivity)]
    calc
      _ ≤ x*(256^2*(log (y+1))^2) := mul_le_mul_of_nonneg_left hpow (by linarith)
      _ = ((256^2/c)*x)*(c*(log (y+1))^2) := by field_simp
      _ ≤ ((256^2/c)*x)*(D*g) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = _ := by ring
  have hroot : y^128 ≤ sqrt x := (le_sqrt (by positivity) (by linarith)).2
    (by rw [←pow_mul];exact hy256)
  have hlog' : (log x)^2 ≤ sqrt x := hlog
  have herr : ((y^16)^2+1)^3*(y^16)^2+(y+1) ≤ 10*g*x/(log x)^2 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (10*sqrt x)*sqrt x := by
        apply mul_le_mul _ hlog' (by positivity) (by positivity)
        exact (error_poly y hy).trans (by gcongr)
      _ = 10*x := by rw [mul_assoc,Real.mul_self_sqrt (by linarith : 0≤x)]
      _ ≤ 10*g*x := by gcongr;linarith
  have hb := shifted_selberg hh X (Y X) ((Y X)^16) (Nat.one_le_pow _ _ (by omega : 1≤Y X))
  push_cast at hb
  change ((shiftedPrimePairs h X).card:ℝ)≤x/D+((y^16)^2+1)^3*(y^16)^2+(y+1) at hb
  change ((shiftedPrimePairs h X).card:ℝ)≤(256^2/c+10)*g*x/(log x)^2
  exact (hb.trans_eq (by ring : _ = x/D+(((y^16)^2+1)^3*(y^16)^2+(y+1)))).trans
    ((add_le_add hmain herr).trans_eq (by ring))

/-- A whole interval of shifts has bounded mean loss, uniformly in its length. -/
theorem averaged_shifts :
    ∃ K : ℝ, 0<K ∧ ∀ a : ℕ, 0<a → ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      (∑ j∈Ioc 0 H,((shiftedPrimePairs (a*j) X).card:ℝ)) ≤
        gapLoss (2*a)*K*H*X/(log X)^2 := by
  obtain ⟨C,hC,hg⟩ := shifted_uniform
  obtain ⟨B,hB,hm⟩ := average_scaled_gap_loss
  refine ⟨C*B,mul_pos hC hB,?_⟩
  intro a ha
  filter_upwards [hg] with X hX
  intro H
  calc
    _ ≤ ∑ j∈Ioc 0 H,C*gapLoss ((2*a)*j)*X/(log X)^2 := sum_le_sum (fun j hj => by
      simpa only [Nat.mul_assoc] using hX (a*j) (Nat.mul_pos ha (mem_Ioc.1 hj).1))
    _ = (∑ j∈Ioc 0 H,gapLoss ((2*a)*j))*(C*X/(log X)^2) := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ (gapLoss (2*a)*B*H)*(C*X/(log X)^2) :=
      mul_le_mul_of_nonneg_right (hm _ (by omega) H) (by positivity)
    _ = _ := by ring

end A399669.Gap

namespace A399669
open Finset Filter Real Topology

theorem averageShiftBound : AverageShiftBound := by
  obtain ⟨C,hC,h⟩ := Gap.averaged_shifts
  refine ⟨GapSelberg.gapLoss 4*C,mul_pos (zero_lt_one.trans_le (GapSelberg.one_le_gapLoss 4)) hC,?_⟩
  filter_upwards [h 2 (by decide)] with X hX
  intro H
  have he : Icc 1 H=Ioc 0 H := by ext j;simp only [mem_Icc,mem_Ioc];omega
  have hle : (badPartners H X).card ≤ ∑ j∈Ioc 0 H,(shiftedPrimePairs (2*j) X).card := by
    rw [badPartners,he]
    exact card_biUnion_le
  exact (show ((badPartners H X).card:ℝ)≤∑ j∈Ioc 0 H,((shiftedPrimePairs (2*j) X).card:ℝ)
    by exact_mod_cast hle).trans (hX H)

end A399669
#print axioms A399669.Gap.shifted_uniform
#print axioms A399669.Gap.averaged_shifts
#print axioms A399669.averageShiftBound
