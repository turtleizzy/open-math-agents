import Dec26DyadicDenominator
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.Localization.FractionRing

/-! The Jacobi sum of a cubic character in the integral Eisenstein basis.
It has norm p and its second coordinate is divisible by three. -/
namespace ThreeCubesResearch.CubicJacobi
open EisensteinResidual QuadraticAlgebra

def root : Eis := ⟨0,1⟩

theorem primitive_root : IsPrimitiveRoot root 3 := by
  have h : root^3=1 := by decide +kernel
  have ho : orderOf root=3 := orderOf_eq_prime h (by decide +kernel)
  rw [IsPrimitiveRoot.iff_def]
  exact ⟨h,fun _ he => ho ▸ orderOf_dvd_of_pow_eq_one he⟩

variable {p : ℕ} [hp : Fact p.Prime]

theorem inverse (χ : MulChar (ZMod p) Eis) :
    χ⁻¹ = χ.ringHomComp (starRingEnd Eis) := by
  apply MulChar.ext'
  intro x
  by_cases hx : IsUnit x
  · have hu : IsUnit (χ x) := hx.map χ
    have hn := isUnit_iff_norm_isUnit.mp hu
    have hpos := norm_nonneg (χ x)
    have e : (χ x).norm=1 := by rcases Int.isUnit_iff.mp hn with h|h <;> omega
    apply mul_left_cancel₀ hu.ne_zero
    rw [←MulChar.mul_apply,mul_inv_cancel,MulChar.one_apply hx]
    change 1 = χ x * star (χ x)
    rw [←algebraMap_norm_eq_mul_star,e,map_one]
  · rw [MulChar.map_nonunit _ hx,MulChar.map_nonunit _ hx]

theorem norm_sum {χ : MulChar (ZMod p) Eis} (ho : orderOf χ=3) :
    (jacobiSum χ χ).norm = (p:ℤ) := by
  let f := algebraMap Eis (FractionRing Eis)
  have fi : Function.Injective f := IsFractionRing.injective _ _
  have ne : χ ≠ 1 := fun h => by rw [h,orderOf_one] at ho;omega
  have prod : χ * χ ≠ 1 := by
    intro h
    have dv := orderOf_dvd_of_pow_eq_one (show χ^2=1 by rw [sq,h])
    rw [ho] at dv
    exact (by decide : ¬3 ∣ (2:ℕ)) dv
  have ne' := (MulChar.ringHomComp_ne_one_iff fi).mpr ne
  have prod' : χ.ringHomComp f * χ.ringHomComp f ≠ 1 := by
    rw [←MulChar.ringHomComp_mul]
    exact (MulChar.ringHomComp_ne_one_iff fi).mpr prod
  have hchar : ringChar (FractionRing Eis) ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero,ZMod.ringChar_zmod_n]
    exact hp.out.ne_zero.symm
  have hh := jacobiSum_mul_jacobiSum_inv hchar ne' ne' prod'
  rw [MulChar.ringHomComp_inv,jacobiSum_ringHomComp,jacobiSum_ringHomComp,
    ←map_mul,ZMod.card,←map_natCast f,fi.eq_iff] at hh
  rw [inverse,jacobiSum_ringHomComp] at hh
  change jacobiSum χ χ * star (jacobiSum χ χ)=(p:Eis) at hh
  rw [←algebraMap_norm_eq_mul_star] at hh
  simpa using congrArg QuadraticAlgebra.re hh

theorem im_three {χ : MulChar (ZMod p) Eis} (hc : χ^3=1)
    (h : 3 ∣ Fintype.card (ZMod p)-1) : 3∣(jacobiSum χ χ).im := by
  obtain ⟨z,_,hz⟩ := exists_jacobiSum_eq_neg_one_add (by decide : 2 < 3)
    hc hc h primitive_root
  have hr : (root-1)^2=(-3:Eis)*root := by decide +kernel
  refine ⟨-(z*root).im,?_⟩
  rw [hz,hr,←mul_assoc,mul_comm z (-3),mul_assoc]
  simp [im_mul]
  ring

end ThreeCubesResearch.CubicJacobi
