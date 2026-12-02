import Mathlib.Tactic

/-! # Affine-linear sections of the sum of three cubes

Over a characteristic-zero field, the target parameter is a sum of cubes of three
affine-linear functions exactly when the Fermat cubic at infinity has a point
whose three coordinates are nonzero.
-/

namespace ThreeCubesResearch.LinearSectionOverCubeRoot

theorem cube_root_linear_identity {R : Type*} [CommRing R] (u t : R) (hu : u ^ 3 = 2) :
    (t + 1) ^ 3 + (t - 1) ^ 3 + (-u * t) ^ 3 = 6 * t := by
  linear_combination -t ^ 3 * hu

variable {K : Type*} [Field K]

def HasAffineSection (K : Type*) [Field K] : Prop :=
  ∃ a b c u v w : K, ∀ t : K, (a * t + u) ^ 3 + (b * t + v) ^ 3 + (c * t + w) ^ 3 = t

private theorem two_terms (a b u v : K) (hc : a ^ 3 + b ^ 3 = 0)
    (hq : a ^ 2 * u + b ^ 2 * v = 0) : a * u ^ 2 + b * v ^ 2 = 0 := by
  by_cases ha : a = 0
  · subst a
    have hb : b = 0 := by simpa using hc
    simp [hb]
  · apply (mul_eq_zero.mp (show a ^ 3 * (a * u ^ 2 + b * v ^ 2) = 0 by
      linear_combination (a ^ 2 * u - b ^ 2 * v) * hq + b * v ^ 2 * hc)).resolve_left
    exact pow_ne_zero _ ha

theorem tangent_affine_identity (a b c t : K) (h : a ^ 3 + b ^ 3 + c ^ 3 = 0) :
    (a * t + b ^ 2) ^ 3 + (b * t - a ^ 2) ^ 3 + (c * t) ^ 3 =
      (-3 * a * b * c ^ 3) * t + (b ^ 6 - a ^ 6) := by
  linear_combination (t ^ 3 + 3 * a * b * t) * h

theorem hasAffineSection_iff [CharZero K] :
    HasAffineSection K ↔ ∃ a b c : K, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ^ 3 + b ^ 3 + c ^ 3 = 0 := by
  constructor
  · rintro ⟨a, b, c, u, v, w, h⟩
    have h₃ : a ^ 3 + b ^ 3 + c ^ 3 = 0 := by
      apply (mul_eq_zero.mp (show 6 * (a ^ 3 + b ^ 3 + c ^ 3) = 0 by
        linear_combination h 2 - 3 * h 1 + 3 * h 0 - h (-1))).resolve_left
      norm_num
    have h₂ : a ^ 2 * u + b ^ 2 * v + c ^ 2 * w = 0 := by
      apply (mul_eq_zero.mp (show 6 * (a ^ 2 * u + b ^ 2 * v + c ^ 2 * w) = 0 by
        linear_combination h 1 + h (-1) - 2 * h 0)).resolve_left
      norm_num
    have h₁ : a * u ^ 2 + b * v ^ 2 + c * w ^ 2 ≠ 0 := by
      intro hz
      have : (2 : K) = 0 := by
        linear_combination -(h 1) + h (-1) + 2 * h₃ + 6 * hz
      exact (by norm_num : (2 : K) ≠ 0) this
    refine ⟨a, b, c, ?_, ?_, ?_, h₃⟩
    · rintro rfl
      simp at h₃ h₂ h₁
      exact h₁ (two_terms b c v w h₃ h₂)
    · rintro rfl
      simp at h₃ h₂ h₁
      exact h₁ (two_terms a c u w h₃ h₂)
    · rintro rfl
      simp at h₃ h₂ h₁
      exact h₁ (two_terms a b u v h₃ h₂)
  · rintro ⟨a, b, c, ha, hb, hc, h⟩
    let k := -3 * a * b * c ^ 3
    let d := b ^ 6 - a ^ 6
    have hk : k ≠ 0 := by dsimp [k]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb) (pow_ne_zero _ hc)
    refine ⟨a / k, b / k, c / k, b ^ 2 - a * d / k, -a ^ 2 - b * d / k, -c * d / k, ?_⟩
    intro t
    have ht := tangent_affine_identity a b c ((t - d) / k) h
    change _ = k * ((t - d) / k) + d at ht
    convert ht using 1 <;> field_simp [hk] <;> ring

theorem hasAffineSection_of_cube_root [CharZero K] (u : K) (hu : u ^ 3 = 2) : HasAffineSection K := by
  apply hasAffineSection_iff.mpr
  refine ⟨1, 1, -u, one_ne_zero, one_ne_zero, ?_, ?_⟩
  · intro hz
    have : u = 0 := neg_eq_zero.mp hz
    norm_num [this] at hu
  · linear_combination -hu

#print axioms cube_root_linear_identity
#print axioms tangent_affine_identity
#print axioms hasAffineSection_iff
#print axioms hasAffineSection_of_cube_root

end ThreeCubesResearch.LinearSectionOverCubeRoot
