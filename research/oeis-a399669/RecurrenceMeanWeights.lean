import PrimeRecurrence
import PairTriangle

namespace A399669.RecurrenceMean
open Filter Topology Real Finset

noncomputable def primeLogSum (t : ℕ) : ℝ := ∑ p∈t.primesLE,log p

theorem primeLogSum_asymptotic :
    Tendsto (fun t : ℕ => primeLogSum t/t) atTop (𝓝 1) := by
  have h := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q:=1) (a:=0) (by decide)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa [primeLogSum,Function.comp_def,Nat.modEq_one,Nat.primesLE_eq_filter_Ioc_zero] using h

theorem primeCounting_asymptotic :
    Tendsto (fun t : ℕ => (t.primesLE.card:ℝ)*log t/t) atTop (𝓝 1) := by
  have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q:=1) (a:=0) (by decide)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa [Function.comp_def,Nat.modEq_one,Nat.primesLE_eq_filter_Ioc_zero] using h

private lemma primeLogSum_last (t : ℕ) (ht : 3≤t) : primeLogSum (lastOddPrime t)=primeLogSum t := by
  have he : (lastOddPrime t).primesLE=t.primesLE := by
    ext p
    rw [Nat.mem_primesLE,Nat.mem_primesLE]
    constructor
    · exact fun ⟨hp,pp⟩ => ⟨hp.trans ((lastOddPrime_bound t).trans (max_le ht le_rfl)),pp⟩
    · exact fun ⟨hp,pp⟩ => ⟨le_lastOddPrime pp hp,pp⟩
  simp [primeLogSum,he]

/-- PNT evaluated at the last available prime controls its difference from
the logarithmic prime sum with an arbitrarily small linear error. -/
private lemma span_theta_bound (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℕ, |(primeSpan t:ℝ)-primeLogSum t| ≤ C+ε*t := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 primeLogSum_asymptotic) ε hε)
  let M := max 3 N
  let C := (M:ℝ)+primeLogSum M+3
  have hθ (n : ℕ) : 0 ≤ primeLogSum n := sum_nonneg fun p _ => log_natCast_nonneg p
  have monoton : Monotone primeLogSum := by
    intro u v huv
    exact sum_le_sum_of_subset_of_nonneg (fun p hp => Nat.mem_primesLE.2
      ⟨(Nat.mem_primesLE.1 hp).1.trans huv,(Nat.mem_primesLE.1 hp).2⟩) fun p _ _ => log_natCast_nonneg p
  have hC : 0≤C := by dsimp [C];linarith [hθ M,Nat.cast_nonneg (α:=ℝ) M]
  refine ⟨C,hC,?_⟩
  intro t
  by_cases h3 : t<3
  · have htM : t≤M := by dsimp [M];omega
    have hspan : (primeSpan t:ℝ)≤M := by exact_mod_cast (primeSpan_le t).trans htM
    rw [abs_le]
    dsimp [C]
    constructor <;> nlinarith [monoton htM,hθ t,hθ M,Nat.cast_nonneg (α:=ℝ) (primeSpan t),
      mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) t),Nat.cast_nonneg (α:=ℝ) M]
  let r := lastOddPrime t
  have hr3 : 3≤r := le_max_left ..
  have hrt : r≤t := (lastOddPrime_bound t).trans (max_le (by omega) le_rfl)
  have hs : (primeSpan t:ℝ) = r-3 := by exact_mod_cast Nat.cast_sub hr3 (R:=ℝ)
  have hrθ : primeLogSum t = primeLogSum r := (primeLogSum_last t (by omega)).symm
  rw [hs,hrθ,abs_le]
  by_cases hr : N≤r
  · have hrpos : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
    have hh := hN r hr
    rw [Real.dist_eq,abs_lt] at hh
    have hl : (1-ε)*(r:ℝ) < primeLogSum r := (lt_div_iff₀ hrpos).1 (by linarith [hh.1])
    have hu : primeLogSum r < (1+ε)*(r:ℝ) := (div_lt_iff₀ hrpos).1 (by linarith [hh.2])
    have hdiff := mul_le_mul_of_nonneg_left (show (r:ℝ)≤(t:ℝ) by exact_mod_cast hrt) hε.le
    have hc' : 3 ≤ C := by dsimp [C];linarith [hθ M,Nat.cast_nonneg (α:=ℝ) M]
    constructor <;> linarith
  · have hrM : r≤M := by dsimp [M];omega
    have hr' : (r:ℝ)≤M := by exact_mod_cast hrM
    dsimp [C]
    constructor <;> linarith [monoton hrM,hθ r,hθ M,Nat.cast_nonneg (α:=ℝ) r,
      Nat.cast_nonneg (α:=ℝ) M,mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) t)]

private lemma log_spread_bound {N t : ℕ} (ht : t≤N) :
    0≤(t.primesLE.card:ℝ)*log N-primeLogSum t ∧
    (t.primesLE.card:ℝ)*log N-primeLogSum t ≤ (N.primesLE.card:ℝ)*log N-primeLogSum N := by
  have eqn (m : ℕ) : (m.primesLE.card:ℝ)*log N-primeLogSum m =
      ∑p∈m.primesLE,(log N-log p) := by simp [sum_sub_distrib,primeLogSum]
  rw [eqn,eqn]
  have hn p (hp : p∈N.primesLE) : 0≤log (N:ℝ)-log (p:ℝ) := sub_nonneg.2
    (log_le_log (by exact_mod_cast (Nat.mem_primesLE.1 hp).2.pos) (by exact_mod_cast (Nat.mem_primesLE.1 hp).1))
  have hsub : t.primesLE ⊆ N.primesLE := fun p hp => Nat.mem_primesLE.2
    ⟨(Nat.mem_primesLE.1 hp).1.trans ht,(Nat.mem_primesLE.1 hp).2⟩
  exact ⟨sum_nonneg (fun p hp => hn p (hsub hp)),sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hn p hp)⟩

/-- The replacement of the arithmetic prime span by π(t)log N costs o(N)
uniformly over all t≤N. No estimate for individual prime gaps is required. -/
theorem span_uniform (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, t≤N →
      |(primeSpan t:ℝ)-(t.primesLE.card:ℝ)*log N| ≤ ε*N := by
  obtain ⟨C,_,hC⟩ := span_theta_bound (ε/3) (by positivity)
  have ht := primeCounting_asymptotic.sub primeLogSum_asymptotic
  rw [sub_self] at ht
  have hz : Tendsto (fun N : ℕ => C/(N:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat C
  filter_upwards [ht.eventually (gt_mem_nhds (show 0<ε/3 by positivity)),
    hz.eventually (gt_mem_nhds (show 0<ε/3 by positivity)),eventually_gt_atTop (0:ℕ)] with N hθ hc hN t htN
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  change (N.primesLE.card:ℝ)*log N/N-primeLogSum N/N < ε/3 at hθ
  rw [←sub_div] at hθ
  have hdiff := (div_lt_iff₀ hn).1 hθ
  have hconst := (div_lt_iff₀ hn).1 hc
  have hsp := abs_le.1 (hC t)
  obtain ⟨hspread,hspread'⟩ := log_spread_bound htN
  have hL := mul_le_mul_of_nonneg_left (show (t:ℝ)≤(N:ℝ) by exact_mod_cast htN) hε.le
  rw [abs_le]
  constructor <;> linarith

end A399669.RecurrenceMean
#print axioms A399669.RecurrenceMean.span_uniform
