import HBMTranslatedCompositeBox

/-! A weighted regular-modulus Type I estimate with explicit power loss. -/
namespace ThreeCubesResearch.HBMTranslatedWeighted
open Finset HBMTranslatedCompositeBox HBMTranslatedCompositeIncidence HBMTranslatedDivisorBound
open HBMTranslatedShortLines HBMTranslatedRectangle PrimeDenominatorForms

noncomputable def errorAt (L : ℕ×ℕ) (X Y : ℕ) (b : ZMod L.1) : ℝ :=
  |(rectangleCount X Y (L.2:ZMod L.1) b:ℝ)-(X:ℝ)*Y/L.1|

private def cap (Q l : ℕ) : ℕ := (Icc 1 (2*Q)).sup (fun q => q.divisors.card^l)

private theorem cap_pow (Q l : ℕ) {k : ℕ} (hk : 0<k) :
    (cap Q l)^k≤((k^k)^(2^k)*(2*Q))^l := by
  by_cases emp : Icc 1 (2*Q)=∅
  · simp [cap,emp,zero_pow hk.ne']
  obtain ⟨q,hq,eq⟩ := exists_mem_eq_sup (Icc 1 (2*Q)) (nonempty_iff_ne_empty.2 emp)
    (fun q => q.divisors.card^l)
  obtain ⟨qp,qhigh⟩ := mem_Icc.1 hq
  have pos : q≠0 := by omega
  rw [cap,eq,←pow_mul,Nat.mul_comm l k,pow_mul]
  gcongr
  exact (tau_pow pos hk).trans (Nat.mul_le_mul_left _ qhigh)

/-- Raising to an arbitrary positive integer power k gives a quantitative
divisor-weighted bound at every modulus with unit slope. Taking k large
makes the exponent loss as small as desired for fixed l. -/
theorem weighted_box_pow {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    (lines : Finset (ℕ×ℕ)) {Q : ℕ}
    (good : ∀ L ∈ lines, 0<L.1 ∧ L.1≤2*Q ∧ L.2<L.1 ∧ IsUnit (L.2:ZMod L.1) ∧ (L.1:ℤ)∣form a b c d L.2 1)
    (X Y : ℕ×ℕ → ℕ) (shift : (L : ℕ×ℕ) → ZMod L.1) (l : ℕ) {k : ℕ} (hk : 0<k) :
    let C := ((k:ℝ)^k)^(2^k:ℕ)
    (∑ L ∈ lines,(L.1.divisors.card:ℝ)^l*errorAt L (X L) (Y L) (shift L))^k ≤
      (C*(2*Q))^l*(2*(Q:ℝ)*(1+Real.log Q)^3)^k*(C*(coeffSize a b c d)*(Q:ℝ)^3) := by
  let D := divisorMax a b c d Q
  let W := cap Q l
  let H : ℝ := ∑ n ∈ Icc 1 Q,1/(n:ℝ)
  let F (L : ℕ×ℕ) := errorAt L (X L) (Y L) (shift L)
  have nonneg (L) : 0≤F L := abs_nonneg _
  have individual {L} (hl : L∈lines) : (L.1.divisors.card:ℝ)^l ≤ W := by
    have he : L.1∈Icc 1 (2*Q) := mem_Icc.2 ⟨(good L hl).1,(good L hl).2.1⟩
    exact_mod_cast (le_sup (s:=Icc 1 (2*Q)) (f:=fun q => q.divisors.card^l) he)
  have bound : ∑ L ∈ lines,(L.1.divisors.card:ℝ)^l*F L ≤ W*(2*Q*D*H^3) := by
    calc
      _ ≤ ∑ L ∈ lines,(W:ℝ)*F L := sum_le_sum (fun L hl => mul_le_mul_of_nonneg_right (individual hl) (nonneg L))
      _ ≤ _ := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (composite_root_box ha irr lines good X Y shift) (by positivity)
  let C := ((k:ℝ)^k)^(2^k:ℕ)
  have Dk : (D:ℝ)^k≤C*(coeffSize a b c d)*(Q:ℝ)^3 := by
    rw [mul_assoc]
    dsimp only [D,C]
    exact_mod_cast (divisorMax_pow ha irr Q hk)
  have Wk : (W:ℝ)^k≤(C*(2*Q))^l := by
    dsimp only [W,C]
    exact_mod_cast (cap_pow Q l hk)
  have Hbound : H≤1+Real.log Q := by
    simpa only [H,one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log Q
  have Hpos : 0≤H := by apply sum_nonneg; intros; positivity
  calc
    _ ≤ ((W:ℝ)*(2*Q*D*H^3))^k := by
      apply pow_le_pow_left₀ _ bound
      apply sum_nonneg
      exact fun L _ => mul_nonneg (by positivity) (nonneg L)
    _ = (W:ℝ)^k*(2*(Q:ℝ)*H^3)^k*(D:ℝ)^k := by ring
    _ ≤ _ := by
      change _≤(C*(2*Q))^l*(2*(Q:ℝ)*(1+Real.log Q)^3)^k*(C*(coeffSize a b c d)*(Q:ℝ)^3)
      gcongr
#print axioms weighted_box_pow
end ThreeCubesResearch.HBMTranslatedWeighted
