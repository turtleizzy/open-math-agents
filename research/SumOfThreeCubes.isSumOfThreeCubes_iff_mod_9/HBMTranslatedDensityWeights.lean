import HBMTranslatedPointIdeals
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Average of the local gcd factor in the primitive-coordinate density.
This controls replacing finite row lengths by their area. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedDensityWeights
open scoped Classical
open Finset NumberField PrimeDenominatorForms HBMTranslatedRegularIdeals HBMTranslatedPointIdeals

theorem multiples {d : ℕ} (dp : 0<d) (B : ℕ) :
    ∑ q ∈ (Icc 1 B).filter (fun q => d∣q),(d:ℝ)/q ≤ ∑ h ∈ Icc 1 B,1/(h:ℝ) := by
  let sub := (Icc 1 B).filter (fun q => d∣q)
  let map (q : ℕ) := q/d
  have eq {q : ℕ} (hq : q∈sub) : d*map q=q := Nat.mul_div_cancel' (mem_filter.1 hq).2
  have pos {q : ℕ} (hq : q∈sub) : 0 < map q := by
    have e := eq hq
    have qp := (mem_Icc.1 (mem_filter.1 hq).1).1
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at e
    omega
  have inject : Set.InjOn map (sub:Set ℕ) := fun _ hx _ hy h => (eq hx).symm.trans
    ((congrArg (fun z => d*z) h).trans (eq hy))
  calc
    _ = ∑ q ∈ sub,1/(map q:ℝ) := by
      apply sum_congr rfl
      intro q hq
      have e : (d:ℝ)*(map q:ℝ)=q := by exact_mod_cast eq hq
      rw [←e]
      field_simp [show (d:ℝ)≠0 by exact_mod_cast dp.ne']
    _ = ∑ h ∈ sub.image map,1/(h:ℝ) := by rw [sum_image inject]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro h hh
        obtain ⟨q,hq,rfl⟩ := mem_image.1 hh
        exact mem_Icc.2 ⟨pos hq,(Nat.div_le_self ..).trans (mem_Icc.1 (mem_filter.1 hq).1).2⟩
      · intros; positivity

/-- The sum of gcd(q,m)/q up to height B is bounded by τ(m) H_B. -/
theorem gcd_sum {m : ℕ} (mp : 0 < m) (B : ℕ) :
    ∑ q ∈ Icc 1 B,(Nat.gcd q m:ℝ)/q≤(m.divisors.card:ℝ)*∑ h ∈ Icc 1 B,1/(h:ℝ) := by
  have major (q : ℕ) : (Nat.gcd q m:ℝ)/q ≤ ∑ d ∈ m.divisors,(if d∣q then (d:ℝ)/q else 0) := by
    have gm : Nat.gcd q m∈m.divisors := Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right ..,mp.ne'⟩
    calc
      _ = (if (Nat.gcd q m)∣q then ((Nat.gcd q m:ℕ):ℝ)/q else 0) := by simp [Nat.gcd_dvd_left]
      _ ≤ _ := single_le_sum (f:=fun d : ℕ => if d∣q then (d:ℝ)/q else 0)
        (fun d _ => by split <;> positivity) gm
  apply (sum_le_sum (fun q (_ : q∈Icc 1 B) => major q)).trans
  rw [sum_comm]
  calc
    _ ≤ ∑ _d ∈ m.divisors,∑ h ∈ Icc 1 B,1/(h:ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [←sum_filter]
      exact multiples (Nat.pos_of_mem_divisors hd) B
    _ = _ := by simp

def cap (B l : ℕ) : ℕ := (Icc 1 B).sup (fun q => q.divisors.card^(l+2))

theorem cap_pow (B l : ℕ) {k : ℕ} (kp : 0<k) : (cap B l)^k≤((k^k)^(2^k)*B)^(l+2) := by
  by_cases emp : Icc 1 B=∅
  · simp [cap,emp,zero_pow kp.ne']
  obtain ⟨q,hq,eq⟩ := exists_mem_eq_sup _ (nonempty_iff_ne_empty.2 emp) (fun q : ℕ => q.divisors.card^(l+2))
  obtain ⟨qp,qb⟩ := mem_Icc.1 hq
  rw [cap,eq,←pow_mul,Nat.mul_comm (l+2) k,pow_mul]
  exact Nat.pow_le_pow_left ((HBMTranslatedDivisorBound.tau_pow (show q≠0 by omega) kp).trans (Nat.mul_le_mul_left _ qb)) _

variable (a b c d : ℤ) [hir : Fact (Irreducible (polynomial a b c d))]
local notation "K" => AdjoinRoot (polynomial a b c d)
local notation "O" => 𝓞 K

/-- The genuine regular-ideal sum of the primitive-density coefficient,
with all divisor weights. The cap is bounded by cap_pow. -/
theorem weighted_gcd (ai : a≠0) (ideals : Finset (Ideal O)) {m M Q : ℕ}
    (mp : 0 < m) (reg : ∀ I∈ideals,Regular a b c d I M Q) (l : ℕ) :
    ∑ I ∈ ideals,(I.absNorm.divisors.card:ℝ)^l*((Nat.gcd I.absNorm m:ℝ)/I.absNorm) ≤
      (cap (2*Q) l:ℝ)*((m.divisors.card:ℝ)*∑ h ∈ Icc 1 (2*Q),1/(h:ℝ)) := by
  let W (q : ℕ) : ℝ := (Nat.gcd q m:ℝ)/q
  have into (I : Ideal O) (hi : I∈ideals) : I.absNorm∈Icc 1 (2*Q) := mem_Icc.2 ⟨(reg I hi).squarefree.ne_zero.bot_lt,(reg I hi).upper⟩
  rw [←sum_fiberwise_of_maps_to into]
  calc
    _ ≤ ∑ q ∈ Icc 1 (2*Q),(cap (2*Q) l:ℝ)*W q := by
      apply sum_le_sum
      intro q hq
      let sub := ideals.filter (fun I => I.absNorm=q)
      have sz : (sub.card:ℝ)≤(q.divisors.card:ℝ)^2 := by exact_mod_cast fiber_card a b c d ai ideals reg q
      have major : (q.divisors.card:ℝ)^(l+2)≤(cap (2*Q) l:ℝ) :=
        by exact_mod_cast (le_sup (s:=Icc 1 (2*Q)) (f:=fun n : ℕ => n.divisors.card^(l+2)) hq)
      calc
        _ = ∑ _I ∈ sub,(q.divisors.card:ℝ)^l*W q := by
          apply sum_congr rfl
          intro I hi
          rw [(mem_filter.1 hi).2]
        _ = (sub.card:ℝ)*((q.divisors.card:ℝ)^l*W q) := by simp
        _ ≤ (q.divisors.card:ℝ)^2*((q.divisors.card:ℝ)^l*W q) := mul_le_mul_of_nonneg_right sz (by dsimp [W];positivity)
        _ = (q.divisors.card:ℝ)^(l+2)*W q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right major (by dsimp [W];positivity)
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (gcd_sum mp (2*Q)) (by positivity)
#print axioms gcd_sum
#print axioms weighted_gcd
end ThreeCubesResearch.HBMTranslatedDensityWeights
