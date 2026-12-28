import Dec26TripleReciprocity
import Mathlib.Tactic.LinearCombination

/-! An integral pair in the classes ±3 modulo nine constrains every affine polar lift. -/
namespace ThreeCubesResearch.PairLift

abbrev F := ZMod 3

def Units (x y : ℤ) : Prop := (x:F)=(y:F) ∧ (x:F)≠0

variable {x y h t r s k : ℤ}

theorem Units.isotropic (hu : Units x y) (e : 3 ∣ x*r^2+y*s^2) :
    3 ∣ r ∧ 3 ∣ s := by
  have a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr e
  push_cast at a
  have test : ∀ X Y R S : F, X=Y → X≠0 → X*R^2+Y*S^2=0 → R=0 ∧ S=0 := by decide
  have z := test x y r s hu.1 hu.2 a
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z.2⟩

theorem Units.linear (hu : Units x y) (e : 3 ∣ x^2*r+y^2*s) : 3 ∣ r^3+s^3 := by
  have a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr e
  push_cast at a
  have test : ∀ X Y R S : F, X=Y → X≠0 → X^2*R+Y^2*S=0 → R^3+S^3=0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  push_cast
  exact test x y r s hu.1 hu.2 a

theorem cube_cancel (e : 3 ∣ r^3+s^3) : 9 ∣ r^3+s^3 := by
  have a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr e
  push_cast at a
  have test : ∀ R S : F, R^3+S^3=0 → R+S=0 := by decide
  have b : 3 ∣ r+s := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    exact test r s a
  obtain ⟨w,hw⟩ := b
  rw [show r=3*w-s by omega]
  exact ⟨3*w^3-3*w^2*s+w*s^2,by ring⟩

theorem split (hu : Units x y) (hk : ¬3 ∣ k)
    (e1 : r^3+s^3=3*k*(h-t)*h^2)
    (e2 : x*r^2+y*s^2=k*(t+3*h)*(h-t))
    (e3 : (x^2*r+y^2*s)*h^2=k*(t^2+2*t*h+3*h^2)*(h-t)) :
    3 ∣ h-t ∧ 3 ∣ r ∧ 3 ∣ s := by
  have d : 3 ∣ h-t := by
    by_cases hh : 3 ∣ h
    · have a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hh
      have b := congrArg (fun w : ℤ => (w:F)) e3
      have c : (k:F) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hk
      push_cast at b
      simp [a,c] at b
      have : 3 ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp b
      omega
    have e : 3 ∣ r^3+s^3 := ⟨k*(h-t)*h^2,by rw [e1];ring⟩
    obtain ⟨w,hw⟩ := cube_cancel e
    have ee : 3 ∣ k*(h-t)*h^2 := by
      refine ⟨w, mul_left_cancel₀ (show (3:ℤ)≠0 by decide) ?_⟩
      rw [←mul_assoc,←mul_assoc,←e1,hw]
      ring
    have h1 := (Int.prime_three.dvd_or_dvd ee).resolve_right
      (fun f => hh (Int.prime_three.dvd_of_dvd_pow f))
    exact (Int.prime_three.dvd_or_dvd h1).resolve_left hk
  exact ⟨d,hu.isotropic (by rw [e2]; exact dvd_mul_of_dvd_right d _)⟩

end ThreeCubesResearch.PairLift
