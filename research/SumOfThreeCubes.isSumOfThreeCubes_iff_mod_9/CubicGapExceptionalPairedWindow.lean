import CubicGapExceptionalPrimitiveNorm
import CubicGapExceptionalGermPatch

/-! Near a locally integral boundary midpoint both old affine points are
integral, with identical coordinate-content valuations, while the primitive
shift retains a uniform lower bound on its p-adic level norm. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalPairedWindow
open CubicGapCrossedGeometry CubicGapExceptionalLocalWindows CubicGapExceptionalPrimitiveNorm
open CubicGapExceptionalContraction CubicPath Set

theorem chart_scale {R : Type*} [CommRing R] (F : Coefficients) (h x y : R) :
    chart F (h*x) (h*y)=scale (h^3) (chart F x y) := by
  funext i; dsimp [chart,scale,TangentPencil.atBinary]; ring

theorem integral_chart_div {K : Type*} [NormedField K] (F : Coefficients) (x y : K)
    (xn : x≠0) (intg : Integral (chart F x y)) : Integral (chart F 1 (y/x)) := by
  have eqn := chart_scale F x 1 (y/x)
  rw [mul_one,mul_div_cancel₀ _ xn] at eqn
  rw [eqn,scale_iff _ (pow_ne_zero 3 xn)] at intg
  exact intg

def coords {K : Type*} [CommRing K] (e : K) (X : K×K×K) := (1+e*X.2.2*X.2.1,X.1+e*X.2.2)

def Old {K : Type*} [NormedField K] (F : Coefficients) (e : K) (ρ : ℝ) : Set (K×K×K) :=
  {X | Integral (chart F (coords e X).1 (coords e X).2) ∧ ‖chart F (coords e X).1 (coords e X).2 3‖=ρ}

theorem old_open {K : Type*} [NormedField K] [IsUltrametricDist K] (F : Coefficients) (e : K)
    {ρ : ℝ} (rn : ρ≠0) : IsOpen (Old F e ρ) := by
  have co : Continuous (coords e) := by unfold coords; fun_prop
  have den : Continuous (fun Q : K×K => chart F Q.1 Q.2 3) := by dsimp [chart,TangentPencil.atBinary]; fun_prop
  have sphere := (IsUltrametricDist.isOpen_sphere (0:K) rn).preimage (den.comp co)
  apply (chart_open F|>.preimage co).inter
  change IsOpen (((fun Q : K×K => chart F Q.1 Q.2 3) ∘ coords e) ⁻¹' {y : K | ‖y‖=ρ})
  simpa only [Metric.sphere,dist_zero_right] using sphere

theorem build (p : ℕ) [Fact p.Prime] (F : Coefficients) (a b c d k j v : ℚ_[p])
    (integ : Integral (chart F 1 j)) (nz : level a b c d k v 1≠0) :
    ∃ ρ C : ℝ, 0<ρ ∧ 0<C ∧ ∃ D : Set (ℚ_[p]×ℚ_[p]×ℚ_[p]), IsOpen D ∧ (j,v,0)∈D ∧
      ∀ X∈D, X∈Old F 1 ρ ∧ X∈Old F (-1) ρ ∧ C<reduced a b c d k X.2.1 ∧
        ‖X.2.2‖*max ‖X.2.1‖ 1 < max ‖X.1‖ 1 := by
  let ρ := ‖chart F 1 j 3‖
  let C₀ := reduced a b c d k v/2
  have rp : 0<ρ := norm_pos_iff.mpr integ.1
  have gr : 0<reduced a b c d k v := div_pos (norm_pos_iff.mpr nz) (by positivity)
  have cp : 0<C₀ := by dsimp [C₀]; linarith
  let G : Set (ℚ_[p]×ℚ_[p]×ℚ_[p]) := {X | C₀<reduced a b c d k X.2.1}
  let H : Set (ℚ_[p]×ℚ_[p]×ℚ_[p]) := {X | ‖X.2.2‖*max ‖X.2.1‖ 1 < max ‖X.1‖ 1}
  have go : IsOpen G := isOpen_lt continuous_const ((reduced_cont ..).comp (continuous_fst.comp continuous_snd))
  have ho : IsOpen H := by apply isOpen_lt <;> fun_prop
  have old (e : ℚ_[p]) : (j,v,0)∈Old F e ρ := by simpa only [Old,mem_setOf_eq,coords,mul_zero,zero_mul,add_zero,ρ,and_true,eq_self] using integ
  refine ⟨ρ,C₀,rp,cp,Old F 1 ρ∩(Old F (-1) ρ∩(G∩H)),
    (old_open F _ rp.ne').inter ((old_open F _ rp.ne').inter (go.inter ho)),⟨old 1,old (-1),?_,?_⟩,fun _ h => h⟩
  · change reduced a b c d k v/2<reduced a b c d k v; linarith
  · change ‖(0:ℚ_[p])‖*max ‖v‖ 1 < max ‖j‖ 1; simp

#print axioms build
end ThreeCubesResearch.CubicGapExceptionalPairedWindow
