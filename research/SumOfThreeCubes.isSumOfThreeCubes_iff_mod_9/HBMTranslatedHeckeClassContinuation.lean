import HBMTranslatedHeckeMellinSeries
import HBMTranslatedHeckeAllClassUniform

/-! An unconditional holomorphic continuation of the genuine
nonprincipal Hecke ideal-class Dirichlet series to Re(s)>2/3, including
odd characters, without invoking a previously assumed Hecke prime theorem. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeClassContinuation
open NumberField NumberField.Units Complex HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedHeckeMellinSeries HBMTranslatedHeckeTentMellin HBMTranslatedHeckeRadialContinuity
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeEvenLift HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeSmoothIdealSaving
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def continuation (J : NZ K) (a : NZ K→ℂ) (s : ℂ) :=
  mellin (count J a) (-3*s)/((norm K J:ℂ)^(-s)*factor (-3*s))

theorem den_ne (J : NZ K) {s : ℂ} (ps : 0<s.re) :
    (norm K J:ℂ)^(-s)*factor (-3*s)≠0 := by
  apply mul_ne_zero
  · exact Complex.cpow_ne_zero_iff.2 (Or.inl (Nat.cast_ne_zero.2 (positive J).ne'))
  · apply HBMTranslatedHeckeTentMellin.nonzero
    simp;linarith

theorem unit (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) :
    ∀ I : NZ K,‖idealValue Q ν I‖≤1 := by
  intro I;rw [idealValue];split <;> simp [value_norm]

theorem agrees (deg : Module.finrank ℚ K=3) (J : NZ K) (a : NZ K→ℂ) (ua : ∀ I,‖a I‖≤1)
    (s : ℂ) (hs : 1<s.re) : continuation J a s=series J a s := by
  have h := identity J a ua s hs
  rw [deg] at h
  norm_num at h
  apply (div_eq_iff (den_ne J (zero_lt_one.trans hs))).2
  simpa [mul_comm] using h

theorem holomorphic (J : NZ K) (a : NZ K→ℂ) (s : ℂ) (hs : 2/3<s.re)
    (h : DifferentiableAt ℂ (fun z => mellin (count J a) (-3*z)) s) :
    DifferentiableAt ℂ (continuation J a) s := by
  apply h.div _ (den_ne J (by linarith))
  apply DifferentiableAt.mul
  · have n : (norm K J:ℂ)≠0 := Nat.cast_ne_zero.2 (positive J).ne'
    simp only [Complex.cpow_def_of_ne_zero n]
    fun_prop
  · have sn (z : ℂ) (p : 0<z.re) : (-3*z)^2≠0 :=
      pow_ne_zero _ (mul_ne_zero (by norm_num) (by intro zs;rw [zs,Complex.zero_re] at p;linarith))
    unfold factor
    fun_prop (disch := exact sn s (by linarith))

theorem for_all (deg : Module.finrank ℚ K=3) (q : ℕ) [NeZero q] (ql : 1<q)
    (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (nc : χ≠1) :
    ∃ t : Fin (rank K)→ℝ,∃ ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
    (∀ i,0≤t i ∧ t i<1) ∧ HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν ∧
    ∀ (J : NZ K) (_ : J.val ≃ₗ[ℤ]Vec),
      (∀ s : ℂ,2/3<s.re → DifferentiableAt ℂ (continuation J (idealValue (modulus (K:=K) q).val ν)) s) ∧
      (∀ s : ℂ,1<s.re → continuation J (idealValue (modulus (K:=K) q).val ν) s=
        series J (idealValue (modulus (K:=K) q).val ν) s) := by
  obtain ⟨_,_,all⟩ := HBMTranslatedHeckeAllClassUniform.simultaneous (K:=K) (deg ▸ (by decide : Odd 3))
  obtain ⟨t,ν,ht,r,eq⟩ := all q ql χ nc
  refine ⟨t,ν,ht,r,?_⟩
  intro J e
  exact ⟨fun s hs => holomorphic J _ s hs ((eq J e).2 s hs),agrees deg J _ (unit _ ν)⟩

#print axioms for_all
end ThreeCubesResearch.HBMTranslatedHeckeClassContinuation
