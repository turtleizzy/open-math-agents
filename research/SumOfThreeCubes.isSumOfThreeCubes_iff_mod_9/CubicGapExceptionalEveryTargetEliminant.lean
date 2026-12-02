import CubicGapExceptionalStandardForms
import CubicGapExceptionalAuxiliaryPoint

/-! All the incidence and auxiliary-prime statements simultaneously hold
on one actual, everywhere locally integral, nodal chart of the target. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalEveryTargetEliminant
open CubicPath CubicGapExceptionalEveryTargetCenter CubicGapExceptionalStandardForms
open CubicGapExceptionalTangentChart CubicGapCrossedGeometry CubicGapExceptionalSlopeEliminant

theorem eliminant {n : ℤ} (hn : n≠0) (W : Ordinary n) :
    let F₀ := F n W.x W.y W.z W.e
    ∃ B : Polynomial ℤ, B≠0 ∧ ∀ (K : Type) [Field K] (s x y r : K) (σ : Perm),
       (r≠0 ∨ x≠0 ∨ y≠0) →
       eqn (a n W.x W.z) (b n W.x W.y W.z) (c n W.x W.y W.z) (d n W.x W.y W.z) (twist W.x W.y W.z) s x y r=0 →
       old F₀ s x y r=0 → out F₀ n σ s x y r=0 → B.eval₂ (Int.castRingHom K) s=0 := by
  obtain ⟨ha,irr⟩ := CubicGapExceptionalTangentIrreducible.irreducible (n:=n) (e:=W.e)
    W.nz.1 W.nz.2.2.1 W.distinct.1 W.distinct.2.1 W.distinct.2.2
  have kn : twist W.x W.y W.z≠0 := by
    rw [discriminant,W.on_surface]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr W.nz.1) W.nz.2.1) (pow_ne_zero _ W.nz.2.2.1))
      (mul_ne_zero hn (pow_ne_zero _ W.nz.2.2.2))
  have surface : On (Polynomial.C (n:ℚ)) (CubicGapCrossedGeometry.chart (F n W.x W.y W.z W.e) (Polynomial.X:Polynomial ℚ) 1) := by
    rw [specialization,Polynomial.C_eq_intCast]
    apply on_surface
    exact_mod_cast W.on_surface
  apply CubicGapExceptionalChartEliminant.geometric n _ _ _ _ _ (O W.x W.y W.z W.e) (R₁ W.x W.z) (R₂ W.x W.y W.z)
    (by simp [R₁,scale,U]) (by simp [R₂,scale,J,TangentPencil.lin,U,V]) W.nz.2.2.2 ha kn irr
    (linear_nonzero hn W.nz.2.2.2 W.nz.1 W.nz.2.1 W.nz.2.2.1 W.distinct.2.1 W.on_surface)
    (nonzero_rows W.nz.1 W.nz.2.2.1 W.distinct.2.1) surface

theorem every {n : ℤ} (hn : n≠0) (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    ∃ W : Ordinary n, ∃ B : Polynomial ℤ, B≠0 ∧ ∀ (K : Type) [Field K] (s x y r : K) (σ : Perm),
       (r≠0 ∨ x≠0 ∨ y≠0) →
       eqn (a n W.x W.z) (b n W.x W.y W.z) (c n W.x W.y W.z) (d n W.x W.y W.z) (twist W.x W.y W.z) s x y r=0 →
       old (F n W.x W.y W.z W.e) s x y r=0 → out (F n W.x W.y W.z W.e) n σ s x y r=0 →
       B.eval₂ (Int.castRingHom K) s=0 := by
  obtain ⟨W⟩ := CubicGapExceptionalEveryTargetCenter.every hn adm
  exact ⟨W,eliminant hn W⟩

#print axioms every
end ThreeCubesResearch.CubicGapExceptionalEveryTargetEliminant
