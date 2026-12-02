import HBMTranslatedCrossMoment
import HBMTranslatedIndexedWedge

/-! The two-cube divisor-weighted incidence bound needed for Class II
boundary cubes, with the actual finite-index trace congruence and both
weights. The statement permits arbitrary subsets of each integer cube. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedBoundaryIncidence
open Finset Matrix NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedIndexedWedge HBMTranslatedPrimitiveTriples HBMTranslatedLatticeBox HBMTranslatedLatticeChart
  HBMTranslatedLowClassEnergy HBMTranslatedIdealCounting HBMTranslatedIdealRefinement HBMTranslatedClassRepresentatives
open scoped Matrix Classical

theorem symmetric (m : ℕ) (x y : Vec) : minors m x y ↔ minors m y x := by
  have move (x y : Vec) (h : minors m x y) : minors m y x := by
    intro i j
    rw [show y i*x j-y j*x i= -(x i*y j-x j*y i) by ring]
    exact dvd_neg.2 (h i j)
  exact ⟨move x y,move y x⟩

variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def t (s : idealSet K J) : ℝ := (divs K (represented K J s)).card

def incidence (U V : Finset (idealSet K J)) (e : J.val≃ₗ[ℤ]Vec) (A : Mat) (n : ℕ) :=
  ∑ s∈U,∑ u∈V,if minors n (A *ᵥ coordinates e s) (A *ᵥ coordinates e u) then t s*t u else 0

theorem two_cubes (degree : Module.finrank ℚ K=3) (J : NZ K) (e : J.val≃ₗ[ℤ]Vec) (B : ℕ) :
    ∃ C : ℝ,∃ P : ℕ,0≤C ∧ ∀ (A : Mat) (_det : A.det≠0) {n S : ℕ} (_np : 0<n) (_ns : n≤S) (_s4 : 4≤S)
      (z₁ z₂ : Vec) (_z₁ : ∀ i,(z₁ i).natAbs≤S^B) (_z₂ : ∀ i,(z₂ i).natAbs≤S^B)
      (U V : Finset (idealSet K J))
      (_box₁ : ∀ t∈U,∀ i,z₁ i≤coordinates e t i ∧ coordinates e t i<z₁ i+S)
      (_box₂ : ∀ t∈V,∀ i,z₂ i≤coordinates e t i ∧ coordinates e t i<z₂ i+S)
      (_prim₁ : ∀ s∈U,Primitive (represented K J s)) (_prim₂ : ∀ s∈V,Primitive (represented K J s)),
      incidence U V e A n ≤ C*(A.det.natAbs:ℝ)^4*(S:ℝ)^6*((Nat.log 2 S:ℝ)+1)^P/(n:ℝ)^2 := by
  obtain ⟨C,P,cp,base⟩ := HBMTranslatedCrossMoment.weighted_cross degree J e B
  refine ⟨C,P,cp,?_⟩
  intro A det n S np ns s4 z₁ z₂ h₁ h₂ U V box₁ box₂ p₁ p₂
  let m := red A n
  let k := bad A n
  obtain ⟨mp,fac,bd⟩ := moduli A np det
  let : NeZero m := ⟨mp.ne'⟩
  have ms : m≤S := (Nat.div_le_self n k).trans ns
  let R (s u : idealSet K J) := minors n (A *ᵥ coordinates e s) (A *ᵥ coordinates e u)
  let budget := C*(S:ℝ)^6*((Nat.log 2 S:ℝ)+1)^P/(m:ℝ)^2
  have inj : Function.Injective (coordinates e) := e.injective.comp (generator_injective K J)
  have row (U V : Finset (idealSet K J)) (z₁ z₂ : Vec) (h₁ : ∀ i,(z₁ i).natAbs≤S^B)
      (b₁ : ∀ s∈U,∀ i,z₁ i≤coordinates e s i ∧ coordinates e s i<z₁ i+S)
      (b₂ : ∀ s∈V,∀ i,z₂ i≤coordinates e s i ∧ coordinates e s i<z₂ i+S)
      (pp : ∀ s∈U,Primitive (represented K J s)) :
      (∑ s∈U,∑ u∈V,if R s u then (t s)^2 else 0)≤budget := by
    let W := V.image (coordinates e)
    have bw (v) (hv : v∈W) : ∀ i,z₂ i≤v i ∧ v i<z₂ i+S := by
      obtain ⟨s,hs,rfl⟩ := mem_image.1 hv
      exact b₂ s hs
    have sz (s) : (V.filter (R s)).card≤(W.filter (minors m (coordinates e s))).card := by
      apply card_le_card_of_injOn (coordinates e) _ inj.injOn
      intro u hu
      obtain ⟨uv,rel⟩ := mem_filter.1 hu
      exact mem_filter.2 ⟨mem_image_of_mem _ uv,HBMTranslatedCrossChart.pull np A _ _ rel⟩
    have cmp := base ms s4 z₁ z₂ h₁ U b₁ pp W bw
    apply le_trans _ cmp
    apply sum_le_sum;intro s hs
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast sz s) (sq_nonneg _)
  have l := row U V z₁ z₂ h₁ box₁ box₂ p₁
  have r := row V U z₂ z₁ h₂ box₂ box₁ p₂
  have rs (s u) : R s u ↔ R u s := symmetric ..
  have ab (s u) : 2*(if R s u then t s*t u else 0)≤(if R s u then (t s)^2 else 0)+(if R u s then (t u)^2 else 0) := by
    by_cases h : R s u
    · simp only [if_pos h,if_pos ((rs s u).1 h)];nlinarith [sq_nonneg (t s-t u)]
    · simp only [if_neg h,if_neg (mt (rs s u).2 h)];norm_num
  have tot : 2*incidence U V e A n≤2*budget := by
    dsimp only [incidence];simp_rw [mul_sum]
    apply (sum_le_sum fun s _ => sum_le_sum fun u _ => ab s u).trans
    simp_rw [sum_add_distrib];rw [sum_comm (f:=fun s u => if R u s then (t u)^2 else 0)]
    linarith
  have m0 : (0:ℝ)< m := by exact_mod_cast mp
  have n0 : (0:ℝ)<n := by exact_mod_cast np
  have f : (m:ℝ)*k=n := by exact_mod_cast fac
  have kb : (k:ℝ)^2≤(A.det.natAbs:ℝ)^4 := by simpa only [←pow_mul] using pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast bd : (k:ℝ)≤(A.det.natAbs:ℝ)^2) 2
  apply (show incidence U V e A n≤budget by linarith).trans
  calc
    budget = C*(k:ℝ)^2*(S:ℝ)^6*((Nat.log 2 S:ℝ)+1)^P/(n:ℝ)^2 := by
      dsimp only [budget];field_simp;rw [←f];ring
    _ ≤ _ := by gcongr

#print axioms two_cubes
end ThreeCubesResearch.HBMTranslatedBoundaryIncidence
