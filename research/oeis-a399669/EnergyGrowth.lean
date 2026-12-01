import EnergyPrimeBox

namespace A399669.Energy
open Filter Real Topology MathlibNt.SieveTheory.LiuWeight

/-- The denominator estimate is uniform in the box length. -/
def DimensionFour : Prop := ∃ c : ℝ, 0<c ∧ ∀ᶠ Y : ℕ in atTop, ∀ N : ℕ,
  c*(log ((Y:ℝ)+1))^4 ≤ truncatedSelbergDenominator (sieve N (primorial Y) (squarefree_primorial Y)) (Y^16)

private lemma error_poly (y : ℝ) (hy : 1≤y) :
    ((y^16)^2+1)^3*(3*(y^16)^2)+4*(y+1) ≤ 32*y^128 := by
  have h32 : 1≤y^32 := one_le_pow₀ hy
  have h128 : y≤y^128 := by simpa only [pow_one] using pow_le_pow_right₀ hy (by decide : 1≤128)
  rw [←pow_mul,show 16*2=32 by decide]
  calc
    _ ≤ (2*y^32)^3*(3*y^32)+4*(y^128+y^128) := by gcongr <;> linarith
    _ = _ := by ring

private lemma log_fourth_le_sqrt : ∀ᶠ N : ℕ in atTop, (log (N:ℝ))^4 ≤ sqrt N := by
  have h := ((isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ)<1/2)).bound zero_lt_one)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop (2:ℕ)] with N hN hn
  change ‖log (N:ℝ)^(4:ℝ)‖ ≤ 1*‖(N:ℝ)^(1/2:ℝ)‖ at hN
  rw [←sqrt_eq_rpow] at hN
  norm_cast at hN
  have hlog : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1≤N by omega))
  simpa [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg hlog] using hN

set_option maxRecDepth 2048 in
theorem triples_bound_of_denominator (hD : DimensionFour) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ((primeTriples N).card:ℝ) ≤ C*(N:ℝ)^3/(log N)^4 := by
  obtain ⟨c,hc,hden⟩ := hD
  let Y (N : ℕ) := Nat.nthRoot 256 N
  have hY : Tendsto Y atTop atTop := tendsto_atTop.2 fun k =>
    (eventually_ge_atTop (k^256)).mono fun N hN => (Nat.le_nthRoot_iff (by decide : 256≠0)).2 hN
  refine ⟨256^4/c+32,by positivity,?_⟩
  filter_upwards [hY.eventually hden,hY.eventually_ge_atTop 2,log_fourth_le_sqrt,eventually_ge_atTop (2:ℕ)]
    with N hden h2 hlog hN
  let y : ℝ := Y N
  let x : ℝ := N
  let D := truncatedSelbergDenominator (sieve N (primorial (Y N)) (squarefree_primorial (Y N))) ((Y N)^16)
  have hy : 1≤y := by dsimp [y];exact_mod_cast (show 1≤Y N by omega)
  have hx : 1<x := by dsimp [x];exact_mod_cast (show 1<N by omega)
  have hl := log_pos hx
  have hly : 0<log (y+1) := log_pos (by linarith)
  have hy256 : y^256≤x := by dsimp only [y,x,Y];exact_mod_cast (Nat.pow_nthRoot_le (a:=N) (.inl (by decide : 256≠0)))
  have hx256 : x≤(y+1)^256 := by dsimp only [y,x,Y];exact_mod_cast (Nat.lt_pow_nthRoot_add_one (by decide : 256≠0) N).le
  have hlogY : log x ≤ 256*log (y+1) := by
    simpa [Real.log_pow] using log_le_log (by linarith : 0<x) hx256
  have hD : c*(log (y+1))^4 ≤ D := hden N
  have hD0 : 0<D := (mul_pos hc (by positivity)).trans_le hD
  have hmain : x^3/D ≤ (256^4/c)*x^3/(log x)^4 := by
    have hpow := pow_le_pow_left₀ hl.le hlogY 4
    rw [mul_pow] at hpow
    rw [div_le_div_iff₀ hD0 (by positivity)]
    calc
      _ ≤ x^3*(256^4*(log (y+1))^4) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((256^4/c)*x^3)*(c*(log (y+1))^4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
  have hroot : y^128 ≤ sqrt x := (le_sqrt (by positivity) (by linarith)).2
    (by rw [←pow_mul];exact hy256)
  have hlog' : (log x)^4 ≤ sqrt x := hlog
  have herr : (((y^16)^2+1)^3*(3*(y^16)^2)+4*(y+1))*x^2 ≤ 32*x^3/(log x)^4 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (32*sqrt x)*x^2*sqrt x := by
        apply mul_le_mul _ hlog' (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right ((error_poly y hy).trans (by gcongr)) (by positivity)
      _ = 32*x^2*(sqrt x)^2 := by ring
      _ = 32*x^3 := by rw [Real.sq_sqrt (by linarith : 0≤x)];ring
  have h := primeTriples_selberg N (Y N) ((Y N)^16) (one_le_pow₀ (by omega : 1≤Y N))
  push_cast at h
  change ((primeTriples N).card:ℝ)≤x^3/D+((y^16)^2+1)^3*(3*(y^16)^2*x^2)+4*(y+1)*x^2 at h
  change ((primeTriples N).card:ℝ)≤(256^4/c+32)*x^3/(log x)^4
  calc
    _ ≤ x^3/D+(((y^16)^2+1)^3*(3*(y^16)^2)+4*(y+1))*x^2 := h.trans_eq (by ring)
    _ ≤ ((256^4/c)*x^3/(log x)^4)+32*x^3/(log x)^4 := add_le_add hmain herr
    _ = _ := by ring

theorem secondMoment_bound_of_denominator (hD : DimensionFour) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ L : ℕ,
      (secondMoment L X:ℝ) ≤ C*(X:ℝ)^3/(log X)^4 := by
  obtain ⟨C,hC,hT⟩ := triples_bound_of_denominator hD
  have ht : Tendsto (fun X : ℕ => 2*X+3) atTop atTop :=
    tendsto_atTop.2 (fun k => (eventually_ge_atTop k).mono fun X hx => by omega)
  refine ⟨125*C,by positivity,?_⟩
  filter_upwards [ht.eventually hT,eventually_ge_atTop (2:ℕ)] with X hX hx
  intro L
  have h0 : 1 < (X:ℝ) := by exact_mod_cast (show 1<X by omega)
  have hl := log_pos h0
  have hlog : log (X:ℝ) ≤ log ((2*X+3:ℕ):ℝ) := by
    apply log_le_log (by linarith)
    exact_mod_cast (show X≤2*X+3 by omega)
  have hN : ((2*X+3:ℕ):ℝ) ≤ 5*X := by exact_mod_cast (show 2*X+3≤5*X by omega)
  apply (show (secondMoment L X:ℝ) ≤ (primeTriples (2*X+3)).card by exact_mod_cast secondMoment_le_triples L X).trans
  apply hX.trans
  calc
    _ ≤ C*(5*X)^3/(log X)^4 := by gcongr
    _ = _ := by ring

end A399669.Energy
#print axioms A399669.Energy.triples_bound_of_denominator
#print axioms A399669.Energy.secondMoment_bound_of_denominator
