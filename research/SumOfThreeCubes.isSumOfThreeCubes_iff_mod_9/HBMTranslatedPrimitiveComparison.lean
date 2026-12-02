import HBMTranslatedIdealGrid

/-! A dyadic Type I comparison for primitive translated coordinates. The
comparison density here is the explicit truncated Möbius sum retaining
the exact interval lengths in each residue class. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedPrimitiveComparison
open scoped Classical ArithmeticFunction.Moebius
open Finset NumberField PrimeDenominatorForms HBMTranslatedNormIdeal HBMTranslatedMobiusIdeals
open HBMTranslatedRegularIdeals HBMTranslatedCompositeIncidence HBMTranslatedScaledBox HBMTranslatedDyadic
open HBMTranslatedIdealGrid HBMTranslatedShortLines ArithmeticFunction

private theorem shift (f : ℕ → ℤ) (N : ℕ) :
    ∑ m ∈ Icc 1 N,f m=∑ j ∈ range N,f (j+1) := by
  rw [←Finset.Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private theorem mu_abs (s : Finset ℕ) (f : ℕ → ℝ) :
    |∑ j ∈ s,(μ (j+1):ℝ)*f j|≤∑ j ∈ s,|f j| := by
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (abs_moebius_le_one (n:=j+1))) (abs_nonneg (f j))).trans_eq (one_mul _)

private theorem compare_row {B D : ℕ} (db : D≤B) (N A : ℕ → ℝ) (count : ℝ)
    (nn : ∀ m,0≤N m) (expansion : count=∑ j ∈ range B,(μ (j+1):ℝ)*N (j+1)) :
    |count-∑ j ∈ range D,(μ (j+1):ℝ)*A (j+1)|≤
      ∑ j ∈ range D,|N (j+1)-A (j+1)|+∑ j ∈ Ico D B,N (j+1) := by
  have eq : count-∑ j ∈ range D,(μ (j+1):ℝ)*A (j+1)=
      (∑ j ∈ range D,(μ (j+1):ℝ)*(N (j+1)-A (j+1)))+∑ j ∈ Ico D B,(μ (j+1):ℝ)*N (j+1) := by
    rw [expansion,←sum_range_add_sum_Ico _ db]
    simp only [mul_sub,sum_sub_distrib]
    ring
  rw [eq]
  apply (abs_add_le ..).trans
  apply add_le_add (mu_abs _ _)
  simpa only [abs_of_nonneg (nn _)] using mu_abs (Ico D B) (fun j => N (j+1))

def main (q X Y m M : ℕ) (r s : ℤ) : ℝ :=
  if unit : IsUnit (M:ZMod m) then
    (spanLen X m (start m M r unit):ℝ)*spanLen Y m (start m M s unit)/(q/Nat.gcd q m:ℕ)
  else 0

variable (a b c d : ℤ) [hir : Fact (Irreducible (polynomial a b c d))]
local notation "K" => AdjoinRoot (polynomial a b c d)
local notation "O" => 𝓞 K

theorem row_error (ai : a≠0) (ideals : Finset (Ideal O)) {m M Q : ℕ} (mp : 0 < m)
    (good : ∀ I∈ideals,Regular a b c d I M Q) (r s : ℤ) (X Y : ℕ)
    (fixed : ∀ p : ℕ,p.Prime → ∃ i j : ℤ,¬(p:ℤ)∣form a b c d (r+M*i) (s+M*j)) :
    ∑ I ∈ ideals,|(HBMTranslatedMobiusIdeals.count a b c d I X Y m M r s:ℝ)-main I.absNorm X Y m M r s| ≤
      (m.divisors.card:ℝ)^3*(2*(Q:ℝ)*divisorMax a b c d Q*(∑ n ∈ Icc 1 Q,1/(n:ℝ))^3) := by
  by_cases u : IsUnit (M:ZMod m)
  · simpa only [main,dif_pos u] using discrepancy a b c d ai ideals good mp u r s X Y
  · simp only [main,dif_neg u,abs_nonunit_count a b c d r s _ u fixed,Nat.cast_zero,sub_zero,abs_zero,sum_const_zero]
    positivity

private theorem interchange (ideals : Finset (Ideal O)) {M : ℕ} (Mp : 0 < M) (m X Y l : ℕ) (r s : ℤ) :
    ∑ I ∈ ideals,(I.absNorm.divisors.card:ℝ)^l*(HBMTranslatedMobiusIdeals.count a b c d I X Y m M r s:ℝ)=
      ∑ w ∈ (grid X Y M r s).filter (both m),(HBMTranslatedLargeDivisor.weight a b c d ideals l w:ℝ) := by
  simp_rw [←common_count a b c d Mp X Y m r s,Nat.cast_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  unfold HBMTranslatedLargeDivisor.weight
  rw [Nat.cast_sum,sum_filter]
  apply sum_congr rfl
  intro I _
  simp only [contains]
  split <;> simp_all

/-- Primitive Type I discrepancy with arbitrary divisor weights. The two
caps V,H satisfy explicit k-th power estimates, so their loss is smaller
than any fixed positive power of Q and B, respectively. -/
theorem primitive_box (ai : a≠0) (ideals : Finset (Ideal O)) {M Q B D k : ℕ}
    (Mp : 0 < M) (dp : 0<D) (db : D≤B) (kp : 0<k) (l : ℕ)
    (good : ∀ I∈ideals,Regular a b c d I M Q) (r s : ℤ) (X Y : ℕ)
    (fixed : ∀ p : ℕ,p.Prime → ∃ i j : ℤ,¬(p:ℤ)∣form a b c d (r+M*i) (s+M*j))
    (bounded : grid X Y M r s ⊆ axis B ×ˢ axis B) :
    let C := (k^k)^(2^k)
    ∃ V H : ℕ, V^k≤(C*(2*Q))^l ∧ H^k≤(C*(a.natAbs^2*coeffSize a b c d*B^3))^(l+3) ∧
      ∑ I ∈ ideals,(I.absNorm.divisors.card:ℝ)^l*
        |(primitiveCount a b c d I X Y M r s:ℝ)-∑ j ∈ range D,(μ (j+1):ℝ)*main I.absNorm X Y (j+1) M r s| ≤
      (V:ℝ)*(∑ j ∈ range D,((j+1).divisors.card:ℝ)^3)*
        (2*(Q:ℝ)*divisorMax a b c d Q*(∑ n ∈ Icc 1 Q,1/(n:ℝ))^3) + (H:ℝ)*4*(B:ℝ)^2/D := by
  let G := grid X Y M r s
  let W (I : Ideal O) := I.absNorm.divisors.card^l
  let V := ideals.sup W
  let N (I : Ideal O) (m : ℕ) : ℝ := HBMTranslatedMobiusIdeals.count a b c d I X Y m M r s
  let A (I : Ideal O) (m : ℕ) := main I.absNorm X Y m M r s
  let E : ℝ := 2*(Q:ℝ)*divisorMax a b c d Q*(∑ n ∈ Icc 1 Q,1/(n:ℝ))^3
  obtain ⟨H,cap,tail⟩ := HBMTranslatedLargeDivisor.large_regular_tail a b c d ai ideals good dp kp G bounded l
  refine ⟨V,H,?_,cap,?_⟩
  · by_cases emp : ideals=∅
    · simp [V,emp,zero_pow kp.ne']
    obtain ⟨I,hI,eq⟩ := exists_mem_eq_sup ideals (nonempty_iff_ne_empty.2 emp) W
    rw [show V=W I from eq]
    change (I.absNorm.divisors.card^l)^k≤_
    rw [←pow_mul,Nat.mul_comm l k,pow_mul]
    exact Nat.pow_le_pow_left ((HBMTranslatedDivisorBound.tau_pow (good I hI).squarefree.ne_zero kp).trans
      (Nat.mul_le_mul_left _ (good I hI).upper)) _
  · have row (I : Ideal O) :
        |(primitiveCount a b c d I X Y M r s:ℝ)-∑ j ∈ range D,(μ (j+1):ℝ)*A I (j+1)|≤
        (∑ j ∈ range D,|N I (j+1)-A I (j+1)|)+∑ j ∈ Ico D B,N I (j+1) := by
      apply compare_row db (N I) (A I) _ (fun _ => Nat.cast_nonneg _)
      have ex := expansion a b c d Mp X Y r s I bounded
      rw [shift] at ex
      dsimp only [N]
      exact_mod_cast ex
    have head : ∑ I ∈ ideals,((W I:ℕ):ℝ)*(∑ j ∈ range D,|N I (j+1)-A I (j+1)|) ≤
        (V:ℝ)*(∑ j ∈ range D,((j+1).divisors.card:ℝ)^3)*E := by
      simp_rw [mul_sum]
      rw [sum_comm]
      calc
        _ ≤ ∑ j ∈ range D,(V:ℝ)*(((j+1).divisors.card:ℝ)^3*E) := by
          apply sum_le_sum
          intro j _
          calc
            _ ≤ ∑ I ∈ ideals,(V:ℝ)*|N I (j+1)-A I (j+1)| := by
              apply sum_le_sum
              intro I hi
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_sup (s:=ideals) (f:=W) hi)) (abs_nonneg _)
            _ ≤ _ := by
              rw [←mul_sum]
              exact mul_le_mul_of_nonneg_left (row_error a b c d ai ideals (Nat.succ_pos _) good r s X Y fixed) (by positivity)
        _ = _ := by simp_rw [←mul_assoc];rw [←sum_mul,←mul_sum]
    have rest : ∑ I ∈ ideals,((W I:ℕ):ℝ)*(∑ j ∈ Ico D B,N I (j+1)) ≤(H:ℝ)*4*(B:ℝ)^2/D := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply le_trans _ tail
      apply le_of_eq
      apply sum_congr rfl
      intro j _
      simpa only [W,N,Nat.cast_pow] using interchange a b c d ideals Mp (j+1) X Y l r s
    apply le_trans _ (add_le_add head rest)
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro I _
    rw [←mul_add]
    simpa only [W,Nat.cast_pow] using mul_le_mul_of_nonneg_left (row I) (Nat.cast_nonneg (W I))

#print axioms row_error
#print axioms primitive_box
end ThreeCubesResearch.HBMTranslatedPrimitiveComparison
