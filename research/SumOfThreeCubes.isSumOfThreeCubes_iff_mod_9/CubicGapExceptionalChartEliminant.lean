import CubicGapExceptionalChartForms
import CubicGapOrbit

/-! The denominator and three nonzero tangent-coordinate directions alone
supply the six-way projective eliminant for a normalized surface chart. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalChartEliminant
open CubicPath CubicGapExceptionalContraction CubicGapExceptionalChartForms
open CubicGapExceptionalCubicCriteria CubicGapExceptionalGeometricSlope
open CubicGapExceptionalSlopeEliminant CubicGapExceptionalPolePartners CubicGapCrossedGeometry Polynomial

theorem geometric (n a b c d k : ℤ) (O U V : Point ℤ) (uz : U 3=0) (vz : V 3=0) (on : O 3≠0)
    (an : a≠0) (kn : k≠0) (irr : Irreducible (P a b c d)) (linear : L a b c d k≠0)
    (nn : ∀ i : Fin 3, U i.castSucc≠0 ∨ V i.castSucc≠0)
    (surface : On (C (n:ℚ)) (chart (forms a b c d k O U V) (X:ℚ[X]) 1)) :
    let F := forms a b c d k O U V
    ∃ B : Polynomial ℤ, B≠0 ∧ ∀ (K : Type) [Field K] (s x y r : K) (σ : Perm),
       (r≠0 ∨ x≠0 ∨ y≠0) → eqn a b c d k s x y r=0 →
       old F s x y r=0 → out F n σ s x y r=0 → B.eval₂ (Int.castRingHom K) s=0 := by
  let F := forms a b c d k O U V
  have top : F 0 3≠0 := by
    change a*O 3+U 3≠0; rw [uz,add_zero]; exact mul_ne_zero an on
  have den (K : Type) [Field K] [CharZero K] (x y : K) : chart F x y 3=0 ↔ cubic (a:K) b c d x y=0 := by
    rw [last _ _ _ _ _ _ _ _ _ _ uz vz]
    have e : (O 3:K)≠0 := by exact_mod_cast on
    simp [e]
  obtain ⟨gp,cop⟩ := gap_coprime an irr linear
  have az : (a:ℚ)≠0 := by exact_mod_cast an
  have oz : (O 3:ℚ)≠0 := by exact_mod_cast on
  have unit : IsUnit (O 3:ℚ[X]) := by rw [←C_eq_intCast]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr oz)
  have value : chart F (X:ℚ[X]) 1 3=(O 3:ℚ[X])*P a b c d := last _ _ _ _ _ _ _ _ _ _ uz vz
  have id : P a b c d=PrimeDenominatorForms.polynomial a b c d := by
    dsimp [P,cubic,PrimeDenominatorForms.polynomial]; simp [C_eq_intCast]
  have nf := CubicGapOrbit.of_irreducible an (id ▸ irr)
  have chart_nf (x y : ℤ) (nz : x≠0 ∨ y≠0) : chart F x y 3≠0 := by
    rw [last _ _ _ _ _ _ _ _ _ _ uz vz]; exact mul_ne_zero on (nf x y nz)
  have deg : (P a b c d).natDegree=3 := by dsimp [P,cubic]; compute_degree!
  have copy (i : Fin 3) := copied a b c d k O U V uz vz on an irr i (nn i)
  obtain ⟨wit⟩ := CubicGapEvaluationBasis.witnesses F 1 0 (Or.inl one_ne_zero) n
    (value ▸ (irreducible_isUnit_mul unit).mpr irr)
    (by rw [value,←C_eq_intCast (O 3),natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr oz),deg])
    copy surface
  have rays : Rays F n := by
    simpa using CubicGapBoundaryBasis.all_rays_from_basis wit n (Or.inl one_ne_zero) chart_nf ⟨0,copy 0⟩
  exact uniform F n a b c d k top rays kn (fun K _ _ => apart an cop (den (algebraicClosure ℚ K))) gp den
    (fun _ _ _ u v nz f => simple an irr u v nz f)

#print axioms geometric
end ThreeCubesResearch.CubicGapExceptionalChartEliminant
