import HBMTranslatedHeckeTentDegreeOne

/-! At every integer height a number field has at most its degree
many distinct prime-ideal powers, including powers of ramified ideals. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePowerFiber
open Finset NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeEuler
  HBMTranslatedHeckeVonMangoldt HBMTranslatedHeckeTentDegreeOne
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

theorem fiber (U : Finset (Power K)) (n : ℕ) (same : ∀ v∈U,height v=n) :
    U.card≤Module.finrank ℚ K := by
  by_cases non : U.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.1 non]
  obtain ⟨v,hv⟩ := non
  have n1 : 1<n := by
    rw [←same v hv,height]
    exact one_lt_pow₀ (norm_gt_one _) (Nat.succ_ne_zero _)
  let p:=n.minFac
  have pp : p.Prime := Nat.minFac_prime n1.ne'
  have pint := Nat.prime_iff_prime_int.1 pp
  have nn : Ideal.span {(p:ℤ)}≠⊥ := by rw [ne_eq,Ideal.span_singleton_eq_bot];exact pint.ne_zero
  let : (Ideal.span {(p:ℤ)}).IsMaximal := ((Ideal.span_singleton_prime pint.ne_zero).2 pint).isMaximal nn
  let A := IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K)
  have maps (w : Power K) (hw : w∈U) : w.1.val.val ∈ A := by
    let P:=w.1.val.val
    have maxi : P.IsMaximal := w.1.property
    let : P.IsMaximal := maxi
    obtain ⟨l,e,ep,lm,lp,pow⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have nh : n=P.absNorm^(w.2+1) := (same w hw).symm
    have dl : p∣l := by
      have hn : p∣n := Nat.minFac_dvd _
      rw [nh,pow,←pow_mul] at hn
      exact pp.dvd_of_dvd_pow hn
    have pl : p=l := (Nat.dvd_prime lp).1 dl |>.resolve_left pp.ne_one
    apply (IsDedekindDomain.mem_primesOverFinset_iff nn (𝓞 K)).2
    exact ⟨maxi.isPrime,(Ideal.liesOver_span_iff maxi.ne_top pint).2 (by simpa [pl] using lm)⟩
  have inj : (U : Set (Power K)).InjOn (fun w => w.1.val.val) := by
    intro u hu w hw eq
    have pw : u.1=w.1 := Subtype.ext (Subtype.ext eq)
    apply Prod.ext pw
    have e := (same u hu).trans (same w hw).symm
    change norm K u.1.val^(u.2+1)=norm K w.1.val^(w.2+1) at e
    rw [pw] at e
    have k := pow_right_injective₀ (zero_lt_one.trans (norm_gt_one w.1)) (norm_gt_one w.1).ne' e
    omega
  exact (card_le_card_of_injOn _ maps inj).trans (Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K nn)

theorem interval {X Y : ℝ} (xp : 0≤X) (xy : X≤Y) (U : Finset (Power K))
    (inside : ∀ v∈U,X<(height v:ℝ) ∧ (height v:ℝ)≤Y) :
    (U.card:ℝ) ≤ (Y-X+1)*Module.finrank ℚ K := by
  let N:=Ioc ⌊X⌋₊ ⌊Y⌋₊
  have maps (v : Power K) (hv : v∈U) : height v∈N :=
    mem_Ioc.2 ⟨(Nat.floor_lt xp).2 (inside v hv).1,(Nat.le_floor_iff (xp.trans xy)).2 (inside v hv).2⟩
  have count : U.card≤N.card*Module.finrank ℚ K := by
    calc
      _ = _ := card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _n∈N,Module.finrank ℚ K := sum_le_sum fun n _ =>
        fiber (U.filter (fun v => height v=n)) n (fun v h => (mem_filter.1 h).2)
      _ = _ := by simp
  have floors : ⌊X⌋₊≤⌊Y⌋₊ := Nat.floor_mono xy
  have nu : (N.card:ℝ)≤Y-X+1 := by
    dsimp [N];rw [Nat.card_Ioc,Nat.cast_sub floors]
    linarith [Nat.floor_le (xp.trans xy),Nat.lt_floor_add_one X]
  exact (show (U.card:ℝ)≤(N.card:ℝ)*Module.finrank ℚ K by exact_mod_cast count).trans
    (mul_le_mul_of_nonneg_right nu (by positivity))

#print axioms fiber
#print axioms interval
end ThreeCubesResearch.HBMTranslatedHeckePowerFiber
