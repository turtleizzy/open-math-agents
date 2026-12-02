import HBMTranslatedTraceGradient
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Quantitative lower bound for at least one lattice-axis coefficient of
the first trace face. The embedding chart may be an arbitrary nonsingular
complex matrix; the lattice directions in that chart are kept explicit. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedTraceSlope
open Finset Matrix HBMTranslatedTraceGradient
open scoped Matrix Classical

def coeff (V W Z : M3 ℂ) (b : V3 ℂ) (i : Fin 3) := h V W b (Zᵀ i)

theorem expansion (V W Z : M3 ℂ) (b r : V3 ℂ) :
    h V W b (Z *ᵥ r)=∑ i,coeff V W Z b i*r i := by
  have e : Z *ᵥ r=∑ i,r i • Zᵀ i := by
    funext i
    simp only [mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,transpose_apply]
    exact sum_congr rfl (fun j _ => mul_comm ..)
  rw [e,Fin.sum_univ_three,Fin.sum_univ_three,h_add,h_add,h_smul,h_smul,h_smul]
  dsimp [coeff];ring

/-- The fixed constant may depend on the three basis matrices. For vectors b
of size O(T) and norm Ω(T³), at least one integral-coordinate slope is Ω(T²). -/
theorem lower (V W Z : M3 ℂ) (vz : V.det≠0) (wz : W.det≠0) (zz : Z.det≠0)
    (nz : ∀ i,W 2 i≠0) {A B : ℝ} (ap : 0<A) (bp : 0<B) :
    ∃ c : ℝ,0<c ∧ ∀ (b : V3 ℂ) (T : ℝ),0<T → (∀ i,‖b i‖≤A*T) →
      B*T^3≤‖∏ i,b i‖ → ∃ i,c*T^2≤‖coeff V W Z b i‖ := by
  let E := ∑ i,∑ j,‖Z⁻¹ i j‖*‖W 1 j/W 2 j‖
  let D := (1+E)*A
  have e0 : 0≤E := sum_nonneg (fun i _ => sum_nonneg (fun j _ => by positivity))
  have dp : 0<D := mul_pos (by linarith) ap
  let c := ‖V.det‖*‖W.det‖*B/(3*D)
  have cp : 0<c := div_pos (mul_pos (mul_pos (norm_pos_iff.2 vz) (norm_pos_iff.2 wz)) bp) (by positivity)
  refine ⟨c,cp,?_⟩
  intro b T tp vec prod
  let r := Z⁻¹ *ᵥ direction W b
  have zr : Z *ᵥ r=direction W b := by
    dsimp [r];rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.2 zz),one_mulVec]
  have rb (i) : ‖r i‖≤D*T := by
    have sub : ∑ j,‖Z⁻¹ i j‖*‖W 1 j/W 2 j‖≤E := single_le_sum (f:=fun i => ∑ j,‖Z⁻¹ i j‖*‖W 1 j/W 2 j‖) (fun i _ => sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))) (mem_univ i)
    have h (j) : ‖Z⁻¹ i j*direction W b j‖≤(‖Z⁻¹ i j‖*‖W 1 j/W 2 j‖)*(A*T) := by
      dsimp [direction];rw [mul_div_assoc,norm_mul,norm_mul]
      calc
        _ ≤ ‖Z⁻¹ i j‖*((A*T)*‖W 1 j/W 2 j‖) := by gcongr;exact vec j
        _ = _ := by ring
    calc
      _ ≤ ∑ j,(‖Z⁻¹ i j‖*‖W 1 j/W 2 j‖)*(A*T) := norm_sum_le_of_le _ (fun j _ => h j)
      _ ≤ (1+E)*(A*T) := by rw [←sum_mul];gcongr;linarith
      _ = _ := by dsimp [D];ring
  have normal := directional V W b nz
  rw [←zr,expansion] at normal
  have value : ‖∑ i,coeff V W Z b i*r i‖=‖V.det‖*‖W.det‖*‖∏ i,b i‖ := by rw [normal,norm_mul,norm_mul,norm_neg]
  by_contra! small
  have lt (i) : ‖coeff V W Z b i*r i‖<(c*T^2)*(D*T) := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (rb i) (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right (small i) (mul_pos dp tp))
  have contradiction : ‖V.det‖*‖W.det‖*(B*T^3)<3*((c*T^2)*(D*T)) := by
    calc
      _ ≤ ‖∑ i,coeff V W Z b i*r i‖ := value.symm ▸ mul_le_mul_of_nonneg_left prod (by positivity)
      _ ≤ ∑ i,‖coeff V W Z b i*r i‖ := norm_sum_le ..
      _ < ∑ _i : Fin 3,(c*T^2)*(D*T) := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => lt i)
      _ = _ := by simp
  have e : ‖V.det‖*‖W.det‖*(B*T^3)=3*((c*T^2)*(D*T)) := by dsimp [c];field_simp
  exact contradiction.ne e

#print axioms lower
end ThreeCubesResearch.HBMTranslatedTraceSlope
