import HBMTranslatedIndexedClassPairs
import HBMTranslatedMobiusSource
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! From the original absolute sum with prescribed trace-wedge content
on a fixed good product cube to the two complete Fourier energies.
Polynomial congruences may vary with the prescribed content. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedGoodCube
open Finset Matrix NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedIndexedClassPairs HBMTranslatedPolynomialKernel HBMTranslatedWeightedCrossTail
  HBMTranslatedClassCompletedEnergy HBMTranslatedMobiusSeparation HBMTranslatedPolylogParameters
  HBMTranslatedNormalPlane HBMTranslatedPrimitiveTriples HBMTranslatedLatticeBox HBMTranslatedLatticeChart
  HBMTranslatedLowClassEnergy HBMTranslatedIdealCounting HBMTranslatedIdealRefinement HBMTranslatedClassRepresentatives Filter
open scoped Matrix Classical
variable {ι : Type*}

theorem wedge_iff (n : ℕ) (x y : Vec) : n∣content (x ⨯₃ y) ↔ minors n x y := by
  rw [dvd_iff]
  constructor
  · intro h i j
    have h0 := h 0;have h1 := h 1;have h2 := h 2
    change (n:ℤ)∣x 1*y 2-x 2*y 1 at h0
    change (n:ℤ)∣x 2*y 0-x 0*y 2 at h1
    change (n:ℤ)∣x 0*y 1-x 1*y 0 at h2
    have flip {x y : ℤ} (h : (n:ℤ)∣x-y) : (n:ℤ)∣y-x := by simpa only [neg_sub] using (dvd_neg.2 h)
    fin_cases i <;> fin_cases j <;>
      first | exact h0 | exact h1 | exact h2 | exact flip h0 | exact flip h1 | exact flip h2 | simp only [sub_self,dvd_zero]
  · intro h i
    fin_cases i <;> first | exact h 1 2 | exact h 2 0 | exact h 0 1

def aux (P : ι→Poly) (level : ι→ℕ) (val : ι→ℤ) (x y : Vec) : Prop :=
  ∀ i,(level i:ℤ)∣ev (P i) x y-val i

variable {K : Type*} [Field K] [NumberField K] {J : NZ K}
def traceRow (A : Mat) (e : J.val ≃ₗ[ℤ] Vec) (s : idealSet K J) := A *ᵥ coordinates e s

def weights (e : J.val ≃ₗ[ℤ] Vec) (a b : idealSet K J→ℂ)
    (P : ℕ→ι→Poly) (level : ℕ→ι→ℕ) (val : ℕ→ι→ℤ) (d : ℕ) (p : idealSet K J×idealSet K J) : ℂ :=
  if aux (P d) (level d) (val d) (coordinates e p.1) (coordinates e p.2) then a p.1*b p.2 else 0

theorem part_eq (A : Mat) (e : J.val ≃ₗ[ℤ] Vec) (U V : Finset (idealSet K J)) (a b : idealSet K J→ℂ)
    (P : ℕ→ι→Poly) (level : ℕ→ι→ℕ) (val : ℕ→ι→ℤ) (d j : ℕ) :
    part (primitiveSet U×ˢprimitiveSet V) (fun p => sz (traceRow A e p.1,traceRow A e p.2))
      (weights e a b P level val) d j=
      fixedSum (d*j) A e U V a b (P d) (level d) (val d) := by
  rw [part,sum_filter,sum_product]
  unfold fixedSum
  apply sum_congr rfl;intro s hs
  apply sum_congr rfl;intro t ht
  simp only [weights,sz,traceRow,wedge_iff,good,aux]
  by_cases h : minors (d*j) (A *ᵥ coordinates e s) (A *ᵥ coordinates e t) <;>
    by_cases u : ∀ i,(level d i:ℤ)∣ev (P d i) (coordinates e s) (coordinates e t)-val d i <;> simp [h,u]

/-- Every fixed good product set (no parallel trace rows), for arbitrary
bounded ideal-divisor coefficients and all prescribed first divisors.
The RHS contains the same genuine classPairs as class_bound in (5.3). -/
theorem reduction (K : Type*) [Field K] [NumberField K] {E : ℝ} (ep : 0≤E) (k₀ : ℕ) :
    ∀ᶠ X : ℝ in atTop,∀ (J : NZ K) (e : J.val ≃ₗ[ℤ] Vec) (A : Mat) (_det : A.det≠0)
    (T : Finset ℕ) (_pos : ∀ d∈T,0<d) (U V : Finset (idealSet K J)) (W D c : ℕ) (_cpos : 0<c)
    (L C Y : ℝ) (_lp : 0≤L) (_cp : 0≤C) (_vp : 0<Y) (_size : (W:ℝ)^3≤C*Y)
    (_wide : HBMTranslatedWideCutoff.cutoff X Y (tau X)≤D)
    (a b : idealSet K J→ℂ) (_a : ∀ s∈primitiveSet U,‖a s‖≤L*(divs K (represented K J s)).card)
    (_b : ∀ t∈primitiveSet V,‖b t‖≤L*(divs K (represented K J t)).card)
    (P : ℕ→ι→Poly) (level : ℕ→ι→ℕ) (val : ℕ→ι→ℤ) (_levels : ∀ d∈T,∀ i,level d i∣c*d)
    (_non : ∀ s∈primitiveSet U,∀ t∈primitiveSet V,traceRow A e s ⨯₃ traceRow A e t≠0)
    (_hu : ∀ s∈primitiveSet U,mag (traceRow A e s)≤W)
    (_hv : ∀ t∈primitiveSet V,mag (traceRow A e t)≤W) (_bound : 2*(W:ℝ)^2≤X^E)
    (_nu : ∀ s∈primitiveSet U,(norm K (represented K J s):ℝ)≤X^E)
    (_nv : ∀ t∈primitiveSet V,(norm K (represented K J t):ℝ)≤X^E),
    let B := primitiveSet U×ˢprimitiveSet V
    let F := (T×ˢIcc 1 (2*W^2)).filter (fun t => t.1*t.2<D)
    (∑ d∈T,‖∑ p∈B.filter (fun p => sz (traceRow A e p.1,traceRow A e p.2)=d),weights e a b P level val d p‖)≤
      (A.det.natAbs:ℝ)^4/2*(classPairs c F e U a+classPairs c F e V b)+16848*C^2*L^2*X*Y/(Real.log X)^k₀ := by
  filter_upwards [HBMTranslatedMobiusSource.truncation K ep k₀] with X tail
  intro J e A det T pos U V W D c cpos L C Y lp cp vp size wide a b amax bmax P level val levels non hu hv lim nu nv
  let B := primitiveSet U×ˢprimitiveSet V
  let F := (T×ˢIcc 1 (2*W^2)).filter (fun t => t.1*t.2<D)
  have inj : Function.Injective (traceRow A e) := (Matrix.mulVec_injective_of_det_ne_zero det).comp (e.injective.comp (generator_injective K J))
  have fin := tail J (traceRow A e) inj T pos B W D L C Y lp cp vp size wide (weights e a b P level val)
    (by intro d hd p hp
        obtain ⟨us,vt⟩ := mem_product.1 hp
        dsimp only [weights];split
        · rw [_root_.norm_mul];apply (mul_le_mul (amax _ us) (bmax _ vt) (norm_nonneg _) (by positivity)).trans_eq;ring
        · rw [norm_zero];positivity)
    (fun p hp => non _ (mem_product.1 hp).1 _ (mem_product.1 hp).2)
    (fun p hp => ⟨hu _ (mem_product.1 hp).1,hv _ (mem_product.1 hp).2⟩) lim
    (fun p hp => ⟨nu _ (mem_product.1 hp).1,nv _ (mem_product.1 hp).2⟩)
  apply fin.trans;apply add_le_add _ le_rfl
  dsimp only [B];simp_rw [part_eq]
  refine comparison cpos F ?_ A det e U V a b (fun p => P p.1) (fun p => level p.1) (fun p => val p.1) ?_
  · intro p hp;obtain ⟨l,r⟩ := mem_product.1 (mem_filter.1 hp).1
    exact Nat.mul_pos (pos _ l) (mem_Icc.1 r).1
  · intro p hp i
    have h := levels _ (mem_product.1 (mem_filter.1 hp).1).1 i
    rw [←Nat.mul_assoc];exact dvd_trans h (dvd_mul_right ..)

#print axioms wedge_iff
#print axioms part_eq
#print axioms reduction
end ThreeCubesResearch.HBMTranslatedGoodCube
