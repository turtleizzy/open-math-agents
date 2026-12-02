import HBMTranslatedHeckeLogWindowBounds

/-! A compact Lipschitz window in logarithmic radius and unit coordinates.
It unfolds to a tent in the logarithm of the ideal norm. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeTentCutoff
open Finset NumberField HBMTranslatedHeckeUnitWindow HBMTranslatedHeckeLogWindowBounds
open scoped Classical NNReal
variable {E : Type*} [PseudoMetricSpace E]

theorem tent_bounded (x : ℝ) : 0≤tent x ∧ tent x≤1 :=
  ⟨le_max_left _ _,max_le zero_le_one (by linarith [abs_nonneg x])⟩

theorem tent_lip : LipschitzWith 1 tent := by
  have a : LipschitzWith 1 (fun x : ℝ => (1:ℝ)-|x|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,show 1-|x|-(1-|y|)=-(|x|-|y|) by ring,abs_neg]
    exact abs_abs_sub_abs_le_abs_sub x y
  exact a.const_max 0

theorem multiply {f g : E→ℝ} {L M : ℝ≥0} (lf : LipschitzWith L f) (lg : LipschitzWith M g)
    (bf : ∀ x,|f x|≤1) (bg : ∀ x,|g x|≤1) : LipschitzWith (L+M) (fun x => f x*g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,show f x*g x-f y*g y=(f x-f y)*g x+f y*(g x-g y) by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,NNReal.coe_add,add_mul]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (bg x) (abs_nonneg _)).trans (by simpa [Real.dist_eq] using lf.dist_le_mul x y)
  · exact (mul_le_mul_of_nonneg_right (bf y) (abs_nonneg _)).trans (by simpa [Real.dist_eq] using lg.dist_le_mul x y)

theorem finite_product {ι : Type*} (S : Finset ι) (f : ι→E→ℝ) (L : ι→ℝ≥0)
    (lf : ∀ i,LipschitzWith (L i) (f i)) (bf : ∀ i x,|f i x|≤1) :
    LipschitzWith (∑ i∈S,L i) (fun x => ∏ i∈S,f i x) := by
  induction S using Finset.induction with
  | empty => simpa using (LipschitzWith.const (1:ℝ) : LipschitzWith 0 fun _ : E => (1:ℝ))
  | @insert i S hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    apply multiply (lf i) ih (bf i)
    intro x;rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => bf j x)

variable (K : Type*) [Field K] [NumberField K]

def cut (v : InfinitePlace K→ℝ) := tent (average K v)*window (components K v)

theorem bounded (v : InfinitePlace K→ℝ) : 0≤cut K v ∧ cut K v≤1 := by
  have a (i : Fin (NumberField.Units.rank K)) := tent_bounded ((components K v) i)
  exact ⟨mul_nonneg (tent_bounded _).1 (prod_nonneg (fun i _ => (a i).1)),
    (mul_le_mul (tent_bounded _).2 (prod_le_one (fun i _ => (a i).1) (fun i _ => (a i).2))
      (prod_nonneg (fun i _ => (a i).1)) zero_le_one).trans_eq (one_mul _)⟩

theorem lipschitz : ∃ L,LipschitzWith L (cut K) := by
  let A := LinearMap.toContinuousLinearMap (𝕜:=ℝ) (average K)
  let B (i : Fin (NumberField.Units.rank K)) := LinearMap.toContinuousLinearMap (𝕜:=ℝ)
    ((LinearMap.proj i).comp (components K))
  let L (i : Fin (NumberField.Units.rank K)) := ‖B i‖₊
  have la : LipschitzWith ‖A‖₊ (fun v => tent (average K v)) := by
    change LipschitzWith ‖A‖₊ (tent ∘ A)
    rw [←one_mul ‖A‖₊];exact tent_lip.comp A.lipschitz
  have lb (i) : LipschitzWith (L i) (fun v => tent (components K v i)) := by
    change LipschitzWith ‖B i‖₊ (tent ∘ B i)
    rw [←one_mul ‖B i‖₊];exact tent_lip.comp (B i).lipschitz
  have b (i) (v : InfinitePlace K→ℝ) : |tent (components K v i)|≤1 := by
    rw [abs_of_nonneg (tent_bounded _).1];exact (tent_bounded _).2
  have p := finite_product univ (fun i v => tent (components K v i)) L lb b
  refine ⟨‖A‖₊+∑ i,L i,multiply la p (fun v => by rw [abs_of_nonneg (tent_bounded _).1];exact (tent_bounded _).2) ?_⟩
  intro v;rw [window,Finset.abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => b i v)

theorem support : ∃ C : ℝ,0<C ∧ ∀ (v : InfinitePlace K→ℝ),cut K v≠0 → ∀ w,|v w|≤C := by
  obtain ⟨C,cp,h⟩ := places K 1
  refine ⟨C,cp,?_⟩
  intro v nz
  have a := left_ne_zero_of_mul nz
  apply h v (right_ne_zero_of_mul nz)
  by_contra! bad
  apply a
  change max 0 (1-|average K v|)=0
  exact max_eq_left (by linarith)

#print axioms lipschitz
#print axioms support
end ThreeCubesResearch.HBMTranslatedHeckeTentCutoff
