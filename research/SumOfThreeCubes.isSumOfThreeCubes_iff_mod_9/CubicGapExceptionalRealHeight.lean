import CubicGapExceptionalRealCones

/-! A uniform coefficient for the cubic lower bound at the two ends of
every sufficiently nearby nonsplit Pell conic. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalRealHeight
open Topology Filter CubicGapExceptionalContraction CubicGapExceptionalLocalGeometry CubicGapExceptionalRealCones

theorem lower (a b c d s₀ t₀ : ℝ) (non : cubic a b c d s₀ t₀≠0)
    (simple : ∀ x y : ℝ, (x≠0 ∨ y≠0) → cubic a b c d x y=0 →
      dx a b c x y≠0 ∨ dy b c d x y≠0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ w : ℝ×ℝ in 𝓝 (s₀,t₀), ∀ (s t r k ell : ℝ), ell≠0 → k≠0 →
      s=ell*w.1 → t=ell*w.2 → ∀ᶠ h : ℝ in atTop, ∀ x y : ℝ, max |x| |y|=h →
      k*polar a b c d s t x y=r^2*level a b c d k s t →
      δ*h^3 < |cubic a b c d (x+r*s) (y+r*t)| := by
  obtain ⟨δ,dp,window⟩ := uniform_cubic a b c d s₀ t₀ non simple
  obtain ⟨W,wW,J,hJ,inside⟩ := mem_nhds_prod_iff.mp window
  refine ⟨δ,dp,?_⟩
  filter_upwards [wW] with w hw
  intro s t r k ell elln kn hs ht
  have tend (e : ℝ) : Tendsto (fun h : ℝ => e/h) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have Jt : ∀ᶠ h : ℝ in atTop, (r*s/h,r*t/h)∈J :=
    ((tend (r*s)).prodMk_nhds (tend (r*t))) hJ
  let z₀ := r^2*level a b c d k s t/(k*ell)
  have zt : Tendsto (fun h : ℝ => z₀/h/h) atTop (𝓝 0) :=
    (tend z₀).div_atTop tendsto_id
  have zp : ∀ᶠ h : ℝ in atTop, |z₀/h/h|<δ :=
    (by simpa using zt.abs : Tendsto (fun h : ℝ => |z₀/h/h|) atTop (𝓝 0)) (gt_mem_nhds dp)
  filter_upwards [Jt,zp,eventually_gt_atTop (0:ℝ)] with h hj hh hp
  intro x y height eqn
  have hn := ne_of_gt hp
  let z : Sphere := ⟨(x/h,y/h),by
    change (x/h,y/h)∈Metric.sphere (0:ℝ×ℝ) 1
    rw [Metric.mem_sphere,dist_zero_right,Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_div,abs_div,abs_of_pos hp,max_div_div_right hp.le _ _,height,div_self hn]⟩
  have joined := inside (Set.mk_mem_prod hw hj)
  have alternatives := joined z
  have small : polar a b c d w.1 w.2 (x/h) (y/h)=z₀/h/h := by
    dsimp [z₀]; rw [←eqn,hs,ht]
    dsimp [polar]; field_simp <;> ring
  change δ < |cubic a b c d (x/h+r*s/h) (y/h+r*t/h)| ∨ δ < |polar a b c d w.1 w.2 (x/h) (y/h)| at alternatives
  rw [small] at alternatives
  have big := alternatives.resolve_right (not_lt_of_ge hh.le)
  have ident : cubic a b c d (x/h+r*s/h) (y/h+r*t/h)*h^3=cubic a b c d (x+r*s) (y+r*t) := by
    dsimp [cubic]; field_simp <;> ring
  rw [←ident,abs_mul,abs_of_pos (pow_pos hp 3)]
  exact mul_lt_mul_of_pos_right big (pow_pos hp 3)

#print axioms lower
end ThreeCubesResearch.CubicGapExceptionalRealHeight
