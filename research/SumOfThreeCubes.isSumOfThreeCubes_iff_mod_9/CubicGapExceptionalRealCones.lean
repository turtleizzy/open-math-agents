import Mathlib
import CubicGapExceptionalLocalGeometry

/-! A uniform real lower bound for the old denominators at either
unbounded end of the varying Pell conics. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalRealCones
open Topology Filter Set CubicGapExceptionalContraction CubicGapExceptionalLocalGeometry

theorem uniform {V B : Type*} [TopologicalSpace V] [TopologicalSpace B] [CompactSpace B]
    (f g : V×B→ℝ) (hf : Continuous f) (hg : Continuous g) (v : V)
    (dis : ∀ z, f (v,z)≠0 ∨ g (v,z)≠0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ q in 𝓝 v, ∀ z, δ < |f (q,z)| ∨ δ < |g (q,z)| := by
  let E : Set ((V×ℝ)×B) := {u | |f (u.1.1,u.2)|≤u.1.2 ∧ |g (u.1.1,u.2)|≤u.1.2}
  have closed : IsClosed E := by
    change IsClosed ({u : (V×ℝ)×B | |f (u.1.1,u.2)|≤u.1.2} ∩ {u | |g (u.1.1,u.2)|≤u.1.2})
    apply IsClosed.inter <;> apply isClosed_le <;> fun_prop
  have ho := (isClosedMap_fst_of_compactSpace E closed).isOpen_compl
  have mem : ((v,0):V×ℝ)∈(Prod.fst '' E)ᶜ := by
    rintro ⟨⟨w,z⟩,h,hw⟩
    change w=(v,0) at hw
    subst w
    rcases dis z with n|n
    · exact (not_le.mpr (abs_pos.mpr n)) h.1
    · exact (not_le.mpr (abs_pos.mpr n)) h.2
  obtain ⟨U,hU,I,hI,inc⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds mem)
  obtain ⟨ε,ep,ei⟩ := Metric.mem_nhds_iff.mp hI
  have hp : ε/2∈I := ei (by simp [Metric.mem_ball,Real.dist_eq,abs_of_pos ep]; linarith)
  refine ⟨ε/2,by positivity,?_⟩
  filter_upwards [hU] with w hw
  intro z
  by_contra! neg
  exact inc (Set.mk_mem_prod hw hp) ⟨((w,ε/2),z),neg,rfl⟩

abbrev Sphere := Metric.sphere (0:ℝ×ℝ) 1

theorem uniform_cubic (a b c d s t : ℝ)
    (non : cubic a b c d s t≠0)
    (simple : ∀ x y : ℝ, (x≠0 ∨ y≠0) → cubic a b c d x y=0 →
      dx a b c x y≠0 ∨ dy b c d x y≠0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ v : (ℝ×ℝ)×(ℝ×ℝ) in 𝓝 ((s,t),(0,0)),
      ∀ z : Sphere, δ < |cubic a b c d (z.1.1+v.2.1) (z.1.2+v.2.2)| ∨
        δ < |polar a b c d v.1.1 v.1.2 z.1.1 z.1.2| := by
  let f : ((ℝ×ℝ)×(ℝ×ℝ))×Sphere → ℝ := fun v =>
    cubic a b c d (v.2.1.1+v.1.2.1) (v.2.1.2+v.1.2.2)
  let g : ((ℝ×ℝ)×(ℝ×ℝ))×Sphere → ℝ := fun v =>
    polar a b c d v.1.1.1 v.1.1.2 v.2.1.1 v.2.1.2
  apply uniform f g (by dsimp [f,cubic]; fun_prop) (by dsimp [g,polar]; fun_prop)
  intro z
  change cubic a b c d (z.1.1+0) (z.1.2+0)≠0 ∨ polar a b c d s t z.1.1 z.1.2≠0
  simp only [add_zero]
  by_contra! h
  have nz : z.1.1≠0 ∨ z.1.2≠0 := by
    by_contra! bad
    have ze : z.1=0 := Prod.ext bad.1 bad.2
    have zz := z.2
    simp [Sphere,Metric.mem_sphere,ze] at zz
  obtain ⟨m,hx,hy⟩ := pole_direction nz h.1 h.2 (simple _ _ nz h.1)
  apply non
  rw [hx,hy]; dsimp [cubic] at h ⊢; linear_combination m^3*h.1

#print axioms uniform_cubic
end ThreeCubesResearch.CubicGapExceptionalRealCones
