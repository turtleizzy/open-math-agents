import HBMTranslatedPrimitive

/-! The large-common-divisor part of the Type I count for all regular cubic
ideals, including arbitrary divisor weights, with an explicit power loss. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedLargeDivisor
open scoped Classical
open Finset NumberField PrimeDenominatorForms HBMTranslatedIdealLines HBMTranslatedNormIdeal
open HBMTranslatedRegularIdeals HBMTranslatedPointIdeals HBMTranslatedDyadic HBMTranslatedShortLines
open HBMTranslatedCompositeIncidence HBMTranslatedPrimitive
variable (a b c d : ℤ) [hir : Fact (Irreducible (polynomial a b c d))]
local notation "L" => AdjoinRoot (polynomial a b c d)
local notation "O" => 𝓞 L
local notation "U" => gen a b c d

def weight (ideals : Finset (Ideal O)) (l : ℕ) (w : ℤ×ℤ) : ℕ :=
  ∑ I ∈ ideals.filter (fun I => (a:O)*w.1+U*w.2∈I),I.absNorm.divisors.card^l

/-- The large-divisor part of HBM (2.23), for regular ideals and signed
nonzero coordinates of height at most B. No coprimality is assumed of the
coordinate pair. The explicit upper bound on H^k controls all constants. -/
theorem large_regular_tail (ai : a≠0) (ideals : Finset (Ideal O)) {M Q : ℕ}
    (good : ∀ I ∈ ideals,Regular a b c d I M Q) {B D k : ℕ} (dp : 0<D) (kp : 0<k)
    (points : Finset (ℤ×ℤ)) (bounded : points ⊆ axis B ×ˢ axis B) (l : ℕ) :
    ∃ H : ℕ, H^k≤((k^k)^(2^k)*(a.natAbs^2*coeffSize a b c d*B^3))^(l+3) ∧
      ∑ j ∈ Ico D B,(∑ w ∈ points.filter (both (j+1)),(weight a b c d ideals l w:ℝ)) ≤
      (H:ℝ)*4*(B:ℝ)^2/D := by
  let W := weight a b c d ideals l
  let H := points.sup W
  refine ⟨H,?_,large_tail dp points bounded (fun w => (W w:ℝ)) H (by positivity) ?_⟩
  · by_cases emp : points=∅
    · simp [H,emp,zero_pow kp.ne']
    obtain ⟨w,hw,eq⟩ := exists_mem_eq_sup points (nonempty_iff_ne_empty.2 emp) W
    have xy := mem_product.1 (bounded hw)
    have bx := (axis_iff _).1 xy.1
    have by' := (axis_iff _).1 xy.2
    let N := (a^2*form a b c d w.1 w.2).natAbs
    have nz : a^2*form a b c d w.1 w.2≠0 :=
      mul_ne_zero (pow_ne_zero _ ai) (nonzero_value ai hir.out by'.1)
    have nh : N≤a.natAbs^2*coeffSize a b c d*B^3 := by
      dsimp only [N]
      rw [Int.natAbs_mul,Int.natAbs_pow,mul_assoc]
      apply Nat.mul_le_mul_left
      apply (value_bound a b c d w).trans
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_left (max_le bx.2 by'.2) _
    have τ := HBMTranslatedDivisorBound.tau_pow (Int.natAbs_pos.2 nz).ne' kp
    have ww := weighted_point a b c d ai ideals good w.1 w.2 nz l
    change W w≤N.divisors.card^(l+3) at ww
    rw [show H=W w from eq]
    calc
      _ ≤ (N.divisors.card^(l+3))^k := Nat.pow_le_pow_left ww _
      _ = (N.divisors.card^k)^(l+3) := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (τ.trans (Nat.mul_le_mul_left _ nh)) _
  · intro w hw
    exact_mod_cast (le_sup (s:=points) (f:=W) hw)
#print axioms large_regular_tail
end ThreeCubesResearch.HBMTranslatedLargeDivisor
