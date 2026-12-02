import HBMTranslatedHeckeSmoothIdeals
import HBMTranslatedHeckePositivity
import Mathlib.NumberTheory.NumberField.DedekindZeta

/-! The Dedekind zeta function on the real Euler half-line majorizes
every unitary Hecke product in the matching half-plane. The residue in
the resulting uniform simple-pole upper bound is the class-number
formula constant of the actual number field. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePoleBound
open Finset Complex NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeAbsolute
  HBMTranslatedHeckeEuler HBMTranslatedHeckePositivity HBMTranslatedHeckeSmoothIdeals Filter Topology
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def normFiber (n : ℕ) (hn : n≠0) :
    ((norm K) ⁻¹' {n}) ≃ {I : Ideal (𝓞 K) // Ideal.absNorm I=n} where
  toFun I := ⟨I.val.val,I.property⟩
  invFun I := ⟨⟨I.val,mem_nonZeroDivisors_iff_ne_zero.2 (by
    intro h;apply hn;rw [←I.property,h,map_zero])⟩,I.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem zeta_eq {σ : ℝ} (hs : 1<σ) :
    dedekindZeta K σ=((∑' I : NZ K,(norm K I:ℝ)^(-σ):ℝ):ℂ) := by
  have hh := (Complex.hasSum_ofReal.2 (summable_ideals K hs).hasSum).tsum_fiberwise (norm K)
  unfold dedekindZeta LSeries
  apply HasSum.tsum_eq
  apply hh.congr_fun
  intro n
  by_cases hn : n=0
  · subst n
    have : IsEmpty ((norm K) ⁻¹' {(0:ℕ)}) := ⟨fun I => (positive I.val).ne' I.property⟩
    simp
  · let e := normFiber (K:=K) n hn
    have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I=n} := (Ideal.finite_setOfPred_absNorm_eq (S:=𝓞 K) n).to_subtype
    let _ := Fintype.ofFinite {I : Ideal (𝓞 K) // Ideal.absNorm I=n}
    let _ := Fintype.ofEquiv {I : Ideal (𝓞 K) // Ideal.absNorm I=n} e.symm
    have ec := Nat.card_congr e
    rw [tsum_fintype,LSeries.term_of_ne_zero hn]
    simp_rw [show ∀ I : (norm K) ⁻¹' {n},norm K I.val=n from fun I => I.property]
    rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,ec,nsmul_eq_mul,
      ofReal_cpow n.cast_nonneg,ofReal_neg,ofReal_natCast,cpow_neg,div_eq_mul_inv]

theorem product_le (a : PrimeIdeals K→ℂ) (unit : ∀ P,‖a P‖≤1) {s : ℂ} (hs : 1<s.re) :
    ‖productValue a s‖≤∑' I : NZ K,(norm K I:ℝ)^(-s.re) := by
  have h := (euler a unit hs).1
  rw [productValue,h.tprod_eq]
  change Tendsto (fun S : Finset (PrimeIdeals K) => ∏ P∈S,(1-localTerm a s P)⁻¹) atTop _ at h
  apply le_of_tendsto' h.norm
  intro S
  refine (Finset.norm_prod_le _ _).trans ?_
  have lb (P : PrimeIdeals K) : ‖(1-localTerm a s P)⁻¹‖≤(1-(norm K P.val:ℝ)^(-s.re))⁻¹ := by
    have sm : (norm K P.val:ℝ)^(-s.re)<1 := by
      rw [←Real.rpow_zero (norm K P.val:ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast norm_gt_one P) (by linarith)
    have l := norm_sub_norm_le (1:ℂ) (localTerm a s P)
    rw [norm_one] at l
    rw [norm_inv]
    exact inv_anti₀ (sub_pos.2 sm) (le_trans (sub_le_sub_left (factor_bound a unit s P) 1) l)
  refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun P _ => lb P)).trans ?_
  rw [←prod_attach S (fun P : PrimeIdeals K => (1-(norm K P.val:ℝ)^(-s.re))⁻¹)]
  simpa only [univ_eq_attach] using finite_product (fun i : S => i.val) Subtype.val_injective hs

theorem residue_majorant (K : Type*) [Field K] [NumberField K] {C : ℝ}
    (hc : dedekindZeta_residue K<C) : ∀ᶠ x : ℝ in 𝓝[>] 1,
    ∀ (a : PrimeIdeals K→ℂ) (_ : ∀ P,‖a P‖≤1) (s : ℂ) (_ : s.re=x),
      (x-1)*‖productValue a s‖≤C := by
  have h := (Complex.continuous_re.tendsto _).comp (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  filter_upwards [h.eventually_le_const hc,self_mem_nhdsWithin] with x hx hpos
  intro a unit s eq
  have h1 : 1<x := hpos
  have y := product_le a unit (show 1<s.re by rwa [eq])
  rw [eq] at y
  refine (mul_le_mul_of_nonneg_left y (by linarith)).trans ?_
  simpa only [Function.comp_apply,zeta_eq h1,←ofReal_sub,←ofReal_one,←ofReal_mul,ofReal_re] using hx

#print axioms zeta_eq
#print axioms product_le
#print axioms residue_majorant
end ThreeCubesResearch.HBMTranslatedHeckePoleBound
