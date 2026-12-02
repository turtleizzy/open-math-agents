import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Evaluation identities for alternating cycles of parameter linear forms.
The analytic supply of cycles and their specialization to a tangent chart
are separate inputs. -/

namespace ThreeCubesResearch.SemiprimeChartCycleDefect
open Polynomial

theorem difference_dvd {k K : Type*} [Field k] [Field K] [Algebra k K]
    (θ : K) (u v : k[X]) (h : aeval θ u = aeval θ v) :
    minpoly k θ ∣ u - v := by
  apply minpoly.dvd k θ
  simp [h]

theorem same_defect {R : Type*} [CommRing R] (u₁ u₂ v₁ v₂ f₂ κ c : R)
    (h₁ : u₁ = v₁ + c * (κ * f₂)) (h₂ : u₂ = v₂ + c * f₂) :
    u₁ - κ*u₂ = v₁ - κ*v₂ ∧
    u₁*v₂-u₂*v₁ = -(c*f₂)*(v₁-κ*v₂) := by
  rw [h₁, h₂]
  constructor <;> ring

theorem equal_product_iff {K : Type*} [Field K] (u₁ u₂ v₁ v₂ f₂ κ c : K)
    (hf : f₂ ≠ 0) (hc : c ≠ 0)
    (h₁ : u₁ = v₁ + c * (κ * f₂)) (h₂ : u₂ = v₂ + c * f₂) :
    u₁*v₂ = u₂*v₁ ↔ u₁ = κ*u₂ ∧ v₁ = κ*v₂ := by
  obtain ⟨hdef, hcross⟩ := same_defect u₁ u₂ v₁ v₂ f₂ κ c h₁ h₂
  have hn : -(c*f₂) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hc hf)
  constructor
  · intro heq
    have hz : -(c*f₂)*(v₁-κ*v₂) = 0 := hcross.symm.trans (sub_eq_zero.mpr heq)
    have hv := (mul_eq_zero.mp hz).resolve_left hn
    exact ⟨sub_eq_zero.mp (hdef.trans hv), sub_eq_zero.mp hv⟩
  · rintro ⟨hu, hv⟩
    rw [hu, hv]
    ring

private theorem binary_isotropic {K : Type*} [Field K] (a b c u v : K)
    (hn : u ≠ 0 ∨ v ≠ 0) (hq : a*u^2 + 2*b*u*v + c*v^2 = 0) :
    ∃ r : K, r^2 = b^2-a*c := by
  by_cases hv : v = 0
  · subst v
    have hu := hn.resolve_right (not_not_intro rfl)
    have ha : a = 0 := (mul_eq_zero.mp (by simpa using hq : a*u^2 = 0)).resolve_right
      (pow_ne_zero 2 hu)
    exact ⟨b, by simp [ha]⟩
  · refine ⟨(a*u+b*v)/v, ?_⟩
    field_simp
    linear_combination a*hq

/-- A nonzero rational flex direction on the affine surface forces a square
of the indicated sign. This applies at any affine center with z nonzero. -/
theorem flex_square {K : Type*} [Field K] (x y z u v w : K) (hz : z ≠ 0)
    (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (tangent : x^2*u+y^2*v+z^2*w = 0)
    (contact : x*u^2+y*v^2+z*w^2 = 0) :
    ∃ r : K, r^2 = -(x^3+y^3+z^3)*x*y*z := by
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! heq
    obtain ⟨hu, hv⟩ := heq
    have hw := (mul_eq_zero.mp (by simpa [hu, hv] using tangent : z^2*w = 0)).resolve_left
      (pow_ne_zero 2 hz)
    simp [hu, hv, hw] at hn
  obtain ⟨r, hr⟩ := binary_isotropic (x*z^4+z*x^4) (z*x^2*y^2)
    (y*z^4+z*y^4) u v huv (by
      linear_combination z^4*contact + z*(x^2*u+y^2*v-z^2*w)*tangent)
  refine ⟨r/z^2, ?_⟩
  field_simp
  linear_combination hr

#print axioms flex_square
#print axioms difference_dvd
#print axioms same_defect
#print axioms equal_product_iff
end ThreeCubesResearch.SemiprimeChartCycleDefect
