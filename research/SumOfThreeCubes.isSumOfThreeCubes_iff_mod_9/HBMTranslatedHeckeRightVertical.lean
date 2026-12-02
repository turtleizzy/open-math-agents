import HBMTranslatedHeckePrimeLogDerivative
import HBMTranslatedHeckePrincipalComparison

/-! A uniform upper bound for the logarithmic derivative on the full
right-hand integration line, also at arbitrarily large vertical height. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRightVertical
open Complex Filter Set NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeAbsolute
  HBMTranslatedHeckeEuler HBMTranslatedHeckePositivity HBMTranslatedHeckePrimeLogDerivative HBMTranslatedHeckePoleBound
open scoped Classical nonZeroDivisors Topology
variable {K : Type*} [Field K] [NumberField K]

theorem right (K : Type*) [Field K] [NumberField K] : ∃ C ε : ℝ,0<C ∧ 0<ε ∧
    ∀ (a : PrimeIdeals K→ℂ) (_ : ∀ P,‖a P‖≤1) (δ : ℝ),0<δ → δ<ε →
    ∀ s : ℂ,1+δ≤ s.re → ‖logDeriv (productValue a) s‖≤C/δ^2 := by
  let A:=dedekindZeta_residue K+1
  have maj : dedekindZeta_residue K<A := by dsimp [A];linarith
  have ap : 0<A := (dedekindZeta_residue_pos K).trans maj
  obtain ⟨b,bl,lim⟩ := (nhdsGT_basis (1:ℝ)).mem_iff.1 (residue_majorant K maj)
  refine ⟨8*A,b-1,by positivity,sub_pos.2 bl,?_⟩
  intro a un δ dp ds s hs
  let u:=1+δ/2
  have up : 1<u := by dsimp [u];linarith
  have ub : u<b := by dsimp [u];linarith
  have sm := summable_ideals K up
  have bound := lim (show u∈Ioo 1 b from ⟨up,ub⟩) _ (omitted_norm (⊤:Ideal (𝓞 K)) 1) (u:ℂ) rfl
  rw [HBMTranslatedHeckePrimeDivergence.principal up,zeta_eq up,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg (fun I : NZ K => Real.rpow_nonneg (Nat.cast_nonneg (norm K I)) _))] at bound
  have sparse : (∑' P : PrimeIdeals K,(norm K P.val:ℝ)^(-u)) ≤ ∑' I : NZ K,(norm K I:ℝ)^(-u) :=
    Summable.tsum_subtype_le (fun I : NZ K => (norm K I:ℝ)^(-u)) {I : NZ K | I.val.IsMaximal}
      (fun I => Real.rpow_nonneg (Nat.cast_nonneg (norm K I)) _) sm
  have q := derivative a un (s:=s) (by linarith)
  rw [←norm_neg, q.2]
  apply (norm_tsum_le_tsum_norm q.1.norm).trans
  have h := q.1.norm.tsum_le_tsum (term_bound a un up (show 0<δ/2 by positivity) (s:=s) (by dsimp [u];linarith))
    ((sm.subtype (fun I : NZ K => I.val.IsMaximal)).mul_left (2/(δ/2)))
  rw [tsum_mul_left] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left sparse (by positivity : 0≤2/(δ/2))).trans
  change (u-1)*(∑' I : NZ K,(norm K I:ℝ)^(-u))≤A at bound
  have cap : (∑' I : NZ K,(norm K I:ℝ)^(-u))≤A/(δ/2) := by
    apply (le_div_iff₀ (by positivity)).2
    dsimp only [u] at bound ⊢
    rw [add_sub_cancel_left,mul_comm] at bound;exact bound
  apply (mul_le_mul_of_nonneg_left cap (by positivity : 0≤2/(δ/2))).trans_eq
  field_simp;ring

#print axioms right
end ThreeCubesResearch.HBMTranslatedHeckeRightVertical
