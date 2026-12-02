import HBMTranslatedIdealVariableLoss
import HBMTranslatedClassRepresentatives

/-! Diagonal of the HBM Type II square. A uniform bound at the varying
sieve exponent suffices in `V ≥ X^(1+τ)`, via the actual divisor ideals
and the bounded multiplicity of class-cone generators. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedDiagonal
open Finset NumberField NumberField.Units NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedIdealCounting HBMTranslatedIdealRefinement HBMTranslatedClassRepresentatives Filter
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

/-- The β-diagonal for a single input ideal, allowing all its cone generators. -/
theorem one_ideal (I : NZ K) (U : Finset (idealSet K J)) (g : idealSet K J→ℂ) (L : ℝ) (lp : 0≤L)
    (weight : ∀ t∈U,‖g t‖≤L*(divs K (represented K J t)).card) :
    (∑ t ∈ U.filter (fun t => (represented K J t).val∣I.val),‖g t‖^2)≤
      (torsionOrder K:ℝ)*L^2*((divs K I).card:ℝ)^3 := by
  let T := U.filter (fun t => (represented K J t).val∣I.val)
  have into (t) (ht : t∈T) : represented K J t∈divs K I := (mem_divs K _ _).2 (mem_filter.1 ht).2
  change (∑ t ∈ T,_)≤_
  rw [←sum_fiberwise_of_maps_to into]
  calc
    _ ≤ ∑ _B ∈ divs K I,(torsionOrder K:ℝ)*(L*(divs K I).card)^2 := by
      apply sum_le_sum
      intro B hB
      let S := T.filter (fun t => represented K J t=B)
      have n := fiber_bound K J T B
      calc
        _ ≤ ∑ _t ∈ S,(L*((divs K I).card:ℝ))^2 := by
          apply sum_le_sum
          intro t ht
          obtain ⟨hu,div⟩ := mem_filter.1 ((mem_filter.1 ht).1 : t∈T)
          have inc : divs K (represented K J t)⊆divs K I := fun v hv =>
            (mem_divs K _ _).2 (dvd_trans ((mem_divs K _ _).1 hv) div)
          exact pow_le_pow_left₀ (norm_nonneg _) ((weight t hu).trans
            (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card inc)) lp)) 2
        _ = (S.card:ℝ)*(L*(divs K I).card)^2 := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 n) (sq_nonneg _)
    _ = _ := by simp;ring

/-- For sufficiently large X the diagonal bounded by one ideal per input
point costs only `X V / Y`, uniformly for all fields' fixed ideal classes,
`V ≥ X^(1+τ)` and `1 ≤ Y ≤ X^(τ/2)`. -/
theorem source (K : Type*) [Field K] [NumberField K] (A : ℝ) (ap : 0≤A) :
    ∀ᶠ X : ℝ in atTop,∀ {D : Type*} (B : Finset D) (T : D→NZ K) (J : NZ K)
      (U : Finset (idealSet K J)) (g : idealSet K J→ℂ) {C L V Y : ℝ},
      0≤C → 0≤L → 0<Y → (B.card:ℝ)≤C*X^2 →
      (∀ x∈B,(norm K (T x):ℝ)≤X^A) → (∀ t∈U,‖g t‖≤L*(divs K (represented K J t)).card) →
      (let τ := 1/(Real.log (Real.log X))^(1/6:ℝ); X^(1+τ)≤V ∧ Y≤X^(τ/2)) →
      (∑ x ∈ B,∑ t ∈ U.filter (fun t => (represented K J t).val∣(T x).val),‖g t‖^2)≤
        (torsionOrder K:ℝ)*L^2*C*(X*V/Y) := by
  filter_upwards [HBMTranslatedIdealVariableLoss.variable_bound K A ap (show (0:ℝ)<1/2 by norm_num) 3,
    eventually_gt_atTop (1:ℝ)] with X τbound X1
  intro D B T J U g C L V Y cp lp yp Bsz sz wt scales
  let τ := 1/(Real.log (Real.log X))^(1/6:ℝ)
  have xp := zero_lt_one.trans X1
  have ub (x) (hx : x∈B) : ((divs K (T x)).card:ℝ)^3≤ X^(τ/2) := by
    have h := τbound (T x) (sz x hx)
    convert h using 1 <;> dsimp [τ] <;> ring
  have scale : X^2 *X^(τ/2)≤X*V/Y := by
    apply (le_div_iff₀ yp).2
    calc
      _ ≤ X^2*X^(τ/2)*X^(τ/2) := mul_le_mul_of_nonneg_left scales.2 (by positivity)
      _ = X*X^(1+τ) := by rw [mul_assoc,←Real.rpow_add xp,show τ/2+τ/2=τ by ring,Real.rpow_add xp,Real.rpow_one];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left scales.1 xp.le
  calc
    _ ≤ ∑ _x ∈ B,(torsionOrder K:ℝ)*L^2*X^(τ/2) := by
      apply sum_le_sum
      intro x hx
      exact (one_ideal (T x) U g L lp wt).trans (mul_le_mul_of_nonneg_left (ub x hx) (by positivity))
    _ = ((torsionOrder K:ℝ)*L^2)*((B.card:ℝ)*X^(τ/2)) := by simp;ring
    _ ≤ ((torsionOrder K:ℝ)*L^2)*((C*X^2)*X^(τ/2)) := by gcongr
    _ ≤ _ := by rw [mul_assoc C,mul_assoc ((torsionOrder K:ℝ)*L^2)];gcongr

#print axioms source
#print axioms one_ideal
end ThreeCubesResearch.HBMTranslatedDiagonal
