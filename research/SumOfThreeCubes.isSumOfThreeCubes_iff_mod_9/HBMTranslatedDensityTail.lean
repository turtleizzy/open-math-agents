import HBMTranslatedRowArea
import HBMTranslatedDivisorTail
import HBMTranslatedMobiusProduct

/-! Completing the truncated Möbius sum to the convergent Euler density,
uniformly after summing over all regular ideals of bounded norm. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedDensityTail
open scoped Classical ArithmeticFunction.Moebius Topology
open Filter Finset NumberField PrimeDenominatorForms HBMTranslatedRowArea HBMTranslatedDensityWeights
open HBMTranslatedMobiusProduct HBMTranslatedRegularIdeals ArithmeticFunction

def trunc (q M X Y D : ℕ) : ℝ := ∑ j ∈ range D,(μ (j+1):ℝ)*area q X Y (j+1) M

theorem scaled (q m M X Y : ℕ) :
    (μ m:ℝ)*area q X Y m M=(X:ℝ)*Y/q*term q M m := by
  simp only [area,term]
  split <;> ring

theorem tendsto_trunc (M X Y : ℕ) {q : ℕ} (qp : 0<q) :
    Tendsto (trunc q M X Y) atTop (𝓝 ((X:ℝ)*Y/q*density q M)) := by
  have summ := (abs_summable M qp).of_norm.hasSum
  have shifted : HasSum (fun j => term q M (j+1)) (density q M) := by
    simpa [density,term] using (hasSum_nat_add_iff' 1).2 summ
  have result := shifted.tendsto_sum_nat.const_mul ((X:ℝ)*Y/q)
  change Tendsto (fun T => ∑ j ∈ range T,(μ (j+1):ℝ)*area q X Y (j+1) M) atTop _
  simpa only [scaled,mul_sum] using result

private theorem interval {D T q M X Y : ℕ} (dt : D≤T) :
    trunc q M X Y T-trunc q M X Y D=∑ m ∈ Ioc D T,(μ m:ℝ)*area q X Y m M := by
  let f (m : ℕ) := (μ m:ℝ)*area q X Y m M
  unfold trunc
  rw [←sum_range_add_sum_Ico (fun j => f (j+1)) dt,add_sub_cancel_left]
  have eq := Finset.sum_Ico_add' f D T 1
  simpa only [Finset.Ico_add_one_right_eq_Icc,show Icc (D+1) T=Ioc D T by ext n;simp] using eq

variable (a b c d : ℤ) [hir : Fact (Irreducible (polynomial a b c d))]
local notation "K" => AdjoinRoot (polynomial a b c d)
local notation "O" => 𝓞 K

private theorem strip_abs (q m M X Y : ℕ) :
    |(μ m:ℝ)*area q X Y m M| ≤ (X:ℝ)*Y/(m:ℝ)^2*((Nat.gcd q m:ℝ)/q) := by
  by_cases cp : M.Coprime m
  · rw [area,if_pos cp,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤(X:ℝ)*Y/(m:ℝ)^2*((Nat.gcd q m:ℝ)/q))]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (abs_moebius_le_one (n:=m))) (by positivity)).trans_eq (one_mul _)
  · rw [area,if_neg cp,mul_zero,abs_zero];positivity

/-- Absolute discrepancy from completing the angular-box primitive density
is O(XY V H_(2Q) (1+log D)/D), with an explicit divisor weight cap V. -/
theorem complete_tail (ai : a≠0) (ideals : Finset (Ideal O)) {M Q D : ℕ} (Dp : 0<D)
    (reg : ∀ I∈ideals,Regular a b c d I M Q) (l X Y : ℕ) :
    ∑ I ∈ ideals,(I.absNorm.divisors.card:ℝ)^l*
      |(X:ℝ)*Y/I.absNorm*density I.absNorm M-trunc I.absNorm M X Y D| ≤
      (X:ℝ)*Y*(cap (2*Q) l:ℝ)*(∑ h ∈ Icc 1 (2*Q),1/(h:ℝ))*
        ((2/(D:ℝ))*((∑ n ∈ Icc 1 D,1/(n:ℝ))+1)) := by
  let W (I : Ideal O) : ℝ := (I.absNorm.divisors.card:ℝ)^l
  let E : ℝ := (X:ℝ)*Y*(cap (2*Q) l:ℝ)*(∑ h ∈ Icc 1 (2*Q),1/(h:ℝ))
  have row (m : ℕ) (mp : 0 < m) :
      ∑ I ∈ ideals,W I*|(μ m:ℝ)*area I.absNorm X Y m M| ≤ E*((m.divisors.card:ℝ)/(m:ℝ)^2) := by
    calc
      _ ≤ ∑ I ∈ ideals,((X:ℝ)*Y/(m:ℝ)^2)*(W I*((Nat.gcd I.absNorm m:ℝ)/I.absNorm)) := by
        apply sum_le_sum
        intro I _
        apply (mul_le_mul_of_nonneg_left (strip_abs I.absNorm m M X Y) (by dsimp [W];positivity)).trans_eq
        ring
      _ ≤ _ := by
        rw [←mul_sum]
        apply (mul_le_mul_of_nonneg_left (weighted_gcd a b c d ai ideals mp reg l) (by positivity : (0:ℝ)≤(X:ℝ)*Y/(m:ℝ)^2)).trans_eq
        dsimp [E]
        ring
  let F (T : ℕ) (I : Ideal O) := W I*|trunc I.absNorm M X Y T-trunc I.absNorm M X Y D|
  have bound (T : ℕ) (dt : D≤T) : ∑ I ∈ ideals,F T I ≤ E*((2/(D:ℝ))*((∑ n ∈ Icc 1 D,1/(n:ℝ))+1)) := by
    calc
      _ ≤ ∑ I ∈ ideals,W I*(∑ m ∈ Ioc D T,|(μ m:ℝ)*area I.absNorm X Y m M|) := by
        apply sum_le_sum
        intro I _
        dsimp only [F]
        rw [interval dt]
        exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by dsimp [W];positivity)
      _ ≤ _ := by
        simp_rw [mul_sum]
        rw [sum_comm]
        apply (sum_le_sum (fun m (hm : m∈Ioc D T) => row m (lt_trans Dp (mem_Ioc.1 hm).1))).trans
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (HBMTranslatedDivisorTail.divisor_tail Dp T) (by dsimp [E];positivity)
  apply le_of_tendsto _ (eventually_atTop.2 ⟨D,bound⟩)
  apply tendsto_finsetSum
  intro I hI
  exact ((tendsto_trunc M X Y (reg I hI).squarefree.ne_zero.bot_lt).sub_const _).abs.const_mul (W I)
#print axioms complete_tail
end ThreeCubesResearch.HBMTranslatedDensityTail
