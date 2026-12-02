import CubicGapCrossedGeometry

/-! Reduction of the exceptional-level calculation to a univariate check
on each algebraic boundary root of the original cubic. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapBoundaryRays
open CubicGapCrossedGeometry Polynomial

/-- Restrict the crossed denominator to a ray through one shifted old pole. -/
def ray {L : Type*} [Field L] (F : Coefficients) (n s t u v : ℤ) (σ : Perm) (α : L) : L[X] :=
  output F n s t (C α*X-(u:L[X])) (X-(v:L[X])) σ

private theorem homogeneous {K : Type*} [Field K] (F : Coefficients) (x y : K) (hy : y≠0) :
    chart F (x/y) 1 3*y^3=chart F x y 3 := by
  simp [chart,TangentPencil.atBinary]
  field_simp

private theorem root_algebraic {K : Type*} [Field K] [CharZero K] (F : Coefficients)
    (top : F 0 3≠0) (α : K) (root : chart F α 1 3=0) : IsAlgebraic ℚ α := by
  let P : ℚ[X] := chart F X 1 3
  have topQ : (F 0 3:ℚ)≠0 := by exact_mod_cast top
  have deg : P.natDegree=3 := by
    dsimp [P,chart,TangentPencil.atBinary]
    push_cast
    compute_degree!
  refine ⟨P,fun h => by rw [h,natDegree_zero] at deg; contradiction,?_⟩
  simpa [P,chart,TangentPencil.atBinary] using root

private theorem on_ray {K : Type} [Field K] [CharZero K] (F : Coefficients) (n s t u v : ℤ)
    {x y : K} (σ : Perm) (top : F 0 3≠0) (pole : chart F (x+u) (y+v) 3=0)
    (cross : output F n s t x y σ=0)
    (finite : ∀ α : algebraicClosure ℚ K, chart F α 1 3=0 → ray F n s t u v σ α≠0) :
    x∈algebraicClosure ℚ K ∧ y∈algebraicClosure ℚ K := by
  let L := algebraicClosure ℚ K
  let : Algebra.IsAlgebraic ℚ L := algebraicClosure.isAlgebraic ℚ K
  by_cases yz : y+v=0
  · have nz : (F 0 3:K)≠0 := by exact_mod_cast top
    rw [yz] at pole
    simp [chart,TangentPencil.atBinary,nz] at pole
    constructor
    · rw [eq_neg_of_add_eq_zero_left pole]; exact L.neg_mem (L.intCast_mem u)
    · rw [eq_neg_of_add_eq_zero_left yz]; exact L.neg_mem (L.intCast_mem v)
  let Y := y+v
  let α := (x+u)/Y
  have root : chart F α 1 3=0 := by
    have h := homogeneous F (x+u) Y yz
    exact (mul_eq_zero.mp (h.trans pole)).resolve_right (pow_ne_zero 3 yz)
  let α₀ : L := ⟨α,mem_algebraicClosure_iff.mpr (root_algebraic F top α root)⟩
  have root₀ : chart F α₀ 1 3=0 := by
    apply Subtype.ext
    simpa [chart,TangentPencil.atBinary,α₀] using root
  have xy : α*Y=x+u := div_mul_cancel₀ _ yz
  have algY : IsAlgebraic L Y := by
    refine ⟨ray F n s t u v σ α₀,finite α₀ root₀,?_⟩
    unfold ray
    change (Polynomial.aeval (R:=L) Y).toRingHom (output F n s t (C α₀*X-(u:L[X])) (X-(v:L[X])) σ)=0
    rw [map_output]
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_sub,map_mul,Polynomial.aeval_C,
      Polynomial.aeval_X,map_intCast]
    change output F n s t (α*Y-u) (Y-v) σ=0
    simpa [xy,Y] using cross
  have memY : Y∈L := mem_algebraicClosure_iff'.mpr (isIntegral_trans Y (isAlgebraic_iff_isIntegral.mp algY))
  have memX : x+u∈L := xy ▸ L.mul_mem α₀.property memY
  constructor
  · simpa using L.sub_mem memX (L.intCast_mem u)
  · simpa [Y] using L.sub_mem memY (L.intCast_mem v)

/-- Each simultaneous input/output pole has *both* parameter coordinates
algebraic, which also permits elimination along any rational linear width. -/
theorem coordinates_from_rays (F : Coefficients) (n s t : ℤ) (top : F 0 3≠0)
    (finite : ∀ (L : Type) [Field L] [CharZero L] (α : L), chart F α 1 3=0 →
      ∀ σ : Perm, ray F n s t s t σ α≠0 ∧ ray F n s t (-s) (-t) σ α≠0)
    (K : Type) [Field K] [CharZero K] (x y : K) (σ : Perm)
    (old : inputs F s t x y=0) (new : output F n s t x y σ=0) :
    x∈algebraicClosure ℚ K ∧ y∈algebraicClosure ℚ K := by
  rcases mul_eq_zero.mp old with h|h
  · exact on_ray F n s t s t σ top h new (fun α r => (finite _ α r σ).1)
  · apply on_ray F n s t (-s) (-t) σ top _ new (fun α r => (finite _ α r σ).2)
    simpa only [Int.cast_neg,←sub_eq_add_neg] using h

/-- Both signs cover the two old endpoints. The tests require only that the
displayed polynomial in one variable is not identically zero at any root. -/
theorem levels_from_rays (F : Coefficients) (n s t : ℤ) (top : F 0 3≠0)
    (finite : ∀ (L : Type) [Field L] [CharZero L] (α : L), chart F α 1 3=0 →
      ∀ σ : Perm, ray F n s t s t σ α≠0 ∧ ray F n s t (-s) (-t) σ α≠0) :
    ∃ B : Polynomial ℤ, B≠0 ∧ ∀ x y p : ℤ, ∀ σ : Perm,
      p∣inputs F s t x y → p∣output F n s t x y σ → p∣B.eval (polar F s t x y) := by
  apply six_exceptional_levels
  intro K _ _ x y σ old new
  obtain ⟨hx,hy⟩ := coordinates_from_rays F n s t top finite K x y σ old new
  let L := algebraicClosure ℚ K
  let xx : L := ⟨x,hx⟩
  let yy : L := ⟨y,hy⟩
  have he := map_polar (algebraMap L K) F s t xx yy
  have mem : polar F s t x y∈L := he ▸ (polar F s t xx yy).property
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (mem_algebraicClosure_iff.mp mem)

#print axioms coordinates_from_rays
#print axioms levels_from_rays
end ThreeCubesResearch.CubicGapBoundaryRays
