import HBMTranslatedDensityTail
import HBMTranslatedPrimitiveFactors

/-! The divisor-weighted primitive Type I estimate, at all regular ideals,
with the complete positive primitive-coordinate Euler density. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedRegularTypeI
open scoped Classical ArithmeticFunction.Moebius
open Finset NumberField PrimeDenominatorForms HBMTranslatedRegularIdeals HBMTranslatedShortLines
open HBMTranslatedPrimitiveComparison HBMTranslatedDensityWeights HBMTranslatedMobiusProduct
open HBMTranslatedRowArea HBMTranslatedDensityTail HBMTranslatedCompositeIncidence
open HBMTranslatedDyadic HBMTranslatedIdealGrid ArithmeticFunction

def harmonicSum (n : ℕ) : ℝ := ∑ j ∈ Icc 1 n,1/(j:ℝ)

private theorem triangle {ι : Type*} (s : Finset ι) (w f a b c : ι → ℝ) (non : ∀ i,0≤w i) :
    ∑ i ∈ s,w i*|f i-c i| ≤
      (∑ i ∈ s,w i*|f i-a i|)+(∑ i ∈ s,w i*|a i-b i|)+(∑ i ∈ s,w i*|c i-b i|) := by
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←mul_add,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (non i)
  rw [abs_sub_comm (c i) (b i)]
  apply (abs_sub_le (f i) (b i) (c i)).trans
  exact add_le_add (abs_sub_le ..) (le_refl _)

variable (a b c d : ℤ) [hir : Fact (Irreducible (polynomial a b c d))]
local notation "K" => AdjoinRoot (polynomial a b c d)
local notation "O" => 𝓞 K

private theorem rounded_sum (ai : a≠0) (ideals : Finset (Ideal O)) {M Q : ℕ}
    (good : ∀ I∈ideals,Regular a b c d I M Q) (l X Y D : ℕ) (r s : ℤ) :
    ∑ I ∈ ideals,(I.absNorm.divisors.card:ℝ)^l*
      |(∑ j ∈ range D,(μ (j+1):ℝ)*main I.absNorm X Y (j+1) M r s)-trunc I.absNorm M X Y D| ≤
      (cap (2*Q) l:ℝ)*harmonicSum (2*Q)*
        ∑ j ∈ range D,((((X:ℝ)+Y)/(j+1)+1)*((j+1).divisors.card:ℝ)) := by
  let W (I : Ideal O) : ℝ := (I.absNorm.divisors.card:ℝ)^l
  let err (I : Ideal O) (m : ℕ) := main I.absNorm X Y m M r s-area I.absNorm X Y m M
  have row (I : Ideal O) :
      |(∑ j ∈ range D,(μ (j+1):ℝ)*main I.absNorm X Y (j+1) M r s)-trunc I.absNorm M X Y D| ≤
        ∑ j ∈ range D,|err I (j+1)| := by
    unfold trunc
    rw [←sum_sub_distrib]
    simp_rw [←mul_sub]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (abs_moebius_le_one (n:=j+1))) (abs_nonneg _)).trans_eq (one_mul _)
  calc
    _ ≤ ∑ I ∈ ideals,W I*(∑ j ∈ range D,|err I (j+1)|) := sum_le_sum
      (fun I _ => mul_le_mul_of_nonneg_left (row I) (by dsimp [W];positivity))
    _ ≤ _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      apply (weighted_area_error a b c d ai ideals (Nat.succ_pos j) good l X Y r s).trans_eq
      dsimp [harmonicSum]
      push_cast
      ring

/-- Full positive Euler main term for regular squarefree-norm ideals.
All side lengths, endpoints, D and k are finite and the constants explicit.
The exceptional ideals in the published Type I estimate are outside this
statement. -/
theorem regular_type_I (ai : a≠0) (ideals : Finset (Ideal O)) {M Q B D k : ℕ}
    (Mp : 0 < M) (dp : 0<D) (db : D≤B) (kp : 0<k) (l : ℕ)
    (good : ∀ I∈ideals,Regular a b c d I M Q) (r s : ℤ) (X Y : ℕ)
    (fixed : ∀ p : ℕ,p.Prime → ∃ i j : ℤ,¬(p:ℤ)∣form a b c d (r+M*i) (s+M*j))
    (bounded : grid X Y M r s ⊆ axis B ×ˢ axis B) :
    let C := (k^k)^(2^k)
    ∃ V H : ℕ, V^k≤(C*(2*Q))^l ∧ H^k≤(C*(a.natAbs^2*coeffSize a b c d*B^3))^(l+3) ∧
      ∑ I ∈ ideals,(I.absNorm.divisors.card:ℝ)^l*
        |(primitiveCount a b c d I X Y M r s:ℝ)-(X:ℝ)*Y/I.absNorm*density I.absNorm M| ≤
      (V:ℝ)*(∑ j ∈ range D,((j+1).divisors.card:ℝ)^3)*
        (2*(Q:ℝ)*divisorMax a b c d Q*(harmonicSum Q)^3)+(H:ℝ)*4*(B:ℝ)^2/D+
      (cap (2*Q) l:ℝ)*harmonicSum (2*Q)*
        (∑ j ∈ range D,((((X:ℝ)+Y)/(j+1)+1)*((j+1).divisors.card:ℝ)))+
      (X:ℝ)*Y*(cap (2*Q) l:ℝ)*harmonicSum (2*Q)*((2/(D:ℝ))*(harmonicSum D+1)) := by
  obtain ⟨V,H,kV,kH,geometry⟩ := primitive_box a b c d ai ideals Mp dp db kp l good r s X Y fixed bounded
  refine ⟨V,H,kV,kH,?_⟩
  apply le_trans _ (add_le_add (add_le_add geometry (rounded_sum a b c d ai ideals good l X Y D r s))
    (complete_tail a b c d ai ideals dp good l X Y))
  apply triangle
  intro _
  positivity
#print axioms regular_type_I
end ThreeCubesResearch.HBMTranslatedRegularTypeI
