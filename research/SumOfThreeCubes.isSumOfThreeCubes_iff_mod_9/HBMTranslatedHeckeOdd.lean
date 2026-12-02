import HBMTranslatedHeckeExtension

/-! In odd degree the sign of the rational norm is an archimedean parity
character, taking -1 to -1. Together with the full unit logarithms it
corrects every character, including those nontrivial on torsion units. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeOdd
open NumberField NumberField.Units HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeExtension
open scoped nonZeroDivisors Classical
variable (K : Type*) [Field K] [NumberField K]

def parity : Kˣ→*Kˣ where
  toFun x := if 0<Algebra.norm ℚ (x:K) then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have nonzero (z : Kˣ) : Algebra.norm ℚ (z:K)≠0 := by simp [Algebra.norm_eq_zero_iff]
    rw [_root_.Units.val_mul,map_mul]
    rcases (nonzero x).lt_or_gt with hx|hx <;> rcases (nonzero y).lt_or_gt with hy|hy <;>
      simp [hx,hy,hx.not_gt,hy.not_gt,mul_pos_iff]

theorem neg_one (odd : Odd (Module.finrank ℚ K)) : parity K (-1) = -1 := by
  have en : Algebra.norm ℚ (-1:K)=-1 := by
    rw [←show algebraMap ℚ K (-1)=-1 by simp,Algebra.norm_algebraMap,odd.neg_one_pow]
  simp [parity,en]

theorem all_bounded (odd : Odd (Module.finrank ℚ K)) (χ : Kˣ→*Phase) :
    ∃ t : Fin (rank K)→ℝ,∃ ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
      (∀ i,0≤t i ∧ t i<1) ∧ ∀ x : Kˣ,ν (toPrincipalIdeal (𝓞 K) K x)=χ x/χ (parity K x)/arch K t x := by
  apply corrected_bounded K (χ/(χ.comp (parity K)))
  intro u hu
  rcases torsion_eq_one_or_neg_one_of_odd_finrank odd ⟨u,hu⟩ with h|h
  · change u=1 at h;subst u;simp
  · change u = -1 at h;subst u
    have eq : unitMap K (-1) = -1 := by apply _root_.Units.ext;simp [unitMap]
    simp [eq,neg_one K odd]

theorem all_characters (odd : Odd (Module.finrank ℚ K)) (χ : Kˣ→*Phase) :
    ∃ t : Fin (rank K)→ℝ,∃ ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
      ∀ x : Kˣ,ν (toPrincipalIdeal (𝓞 K) K x)=χ x/χ (parity K x)/arch K t x := by
  obtain ⟨t,ν,_,h⟩ := all_bounded K odd χ
  exact ⟨t,ν,h⟩

#print axioms neg_one
#print axioms all_characters
end ThreeCubesResearch.HBMTranslatedHeckeOdd
