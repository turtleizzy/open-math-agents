import Dec26GUEisenstein
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Lemmas

/-! A split cubic and the exact lattice giving integral three-cube outputs.
The input coordinates on the split cubic may be rational. -/

namespace ThreeCubesResearch.GUSplit

open Polynomial

def Row (s r z : ℤ) (b t : ℚ) : Prop :=
  z = b+3*s*t^2 ∧ (r:ℚ) = -t*(b+2*z)

def Lattice (s r z b c d h a : ℤ) : Prop :=
  0 < d ∧ IsCoprime c d ∧ s=d^2*h ∧ r= -c*a ∧
    z=b+3*h*c^2 ∧ d*a=3*(b+2*h*c^2)

theorem row_root {s r z : ℤ} {b t : ℚ} (pt : Row s r z b t) :
    b^3+3*z*b^2=4*(z:ℚ)^3-3*s*(r:ℚ)^2 := by
  obtain ⟨hz,hr⟩ := pt
  rw [hr,hz]
  ring

/-- The first input is necessarily integral, even if it was allowed to
be rational. -/
theorem row_integral {s r z : ℤ} {b t : ℚ} (pt : Row s r z b t) :
    ∃ B : ℤ, b=B := by
  let f : ℤ[X] := X^3 + C (3*z)*X^2 - C (4*z^3-3*s*r^2)
  have rt : aeval b f = 0 := by
    simp only [f,map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C]
    norm_num
    linear_combination row_root pt
  obtain ⟨B,hB,_⟩ := exists_integer_of_is_root_of_monic
    (show f.Monic by dsimp [f]; monicity!) rt
  exact ⟨B,hB⟩

theorem square_denominator {s r z b c d : ℤ} (hd : 0 < d) (cp : IsCoprime c d)
    (hz : d^2*(z-b) = 3*s*c^2) (hr : d*r= -c*(b+2*z)) :
    ∃ h a : ℤ, Lattice s r z b c d h a := by
  have da : d ∣ b+2*z := by
    apply cp.symm.dvd_of_dvd_mul_left
    exact ⟨-r,by linear_combination hr⟩
  have ds : d^2 ∣ s := by
    apply (cp.symm.pow (m:=2) (n:=2)).dvd_of_dvd_mul_right
    by_cases h3 : (3:ℤ) ∣ d
    · obtain ⟨w,hw⟩ : (3:ℤ) ∣ z-b := by
        have hb := dvd_trans h3 da
        omega
      exact ⟨w, by
        apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
        linear_combination -hz+d^2*hw⟩
    · apply ((Int.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_left
          (m:=2)).dvd_of_dvd_mul_left
      exact ⟨z-b, by linear_combination -hz⟩
  obtain ⟨a,ha⟩ := da
  obtain ⟨h,hh⟩ := ds
  have e : z=b+3*h*c^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd.ne')
    linear_combination hz + 3*c^2*hh
  refine ⟨h,a,hd,cp,hh,?_,e,by linear_combination -ha+2*e⟩
  apply mul_left_cancel₀ hd.ne'
  linear_combination hr - c*ha

theorem row_lattice {s r z : ℤ} {b t : ℚ} (pt : Row s r z b t) :
    ∃ B h a : ℤ, b=B ∧ Lattice s r z B t.num t.den h a := by
  obtain ⟨B,rfl⟩ := row_integral pt
  obtain ⟨hz,hr⟩ := pt
  have nd : (t.den:ℚ)≠0 := by exact_mod_cast t.den_ne_zero
  rw [← Rat.num_div_den t] at hz hr
  have f : (t.den:ℤ)^2*(z-B) = 3*s*t.num^2 := by
    have g : (t.den:ℚ)^2*((z:ℚ)-B) = 3*s*(t.num:ℚ)^2 := by
      field_simp at hz
      linear_combination hz
    exact_mod_cast g
  have j : (t.den:ℤ)*r = -t.num*(B+2*z) := by
    have g : (t.den:ℚ)*r = -(t.num:ℚ)*(B+2*z) := by
      field_simp at hr
      linear_combination hr
    exact_mod_cast g
  obtain ⟨h,a,hp⟩ := square_denominator (by exact_mod_cast t.den_pos)
      t.isCoprime_num_den f j
  exact ⟨B,h,a,rfl,hp⟩

theorem lattice_row {s r z b c d h a : ℤ} (pt : Lattice s r z b c d h a) :
    Row s r z b (c/d) := by
  obtain ⟨hd,_,rfl,rfl,rfl,ha⟩ := pt
  have nd : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
  have ha' : (d:ℚ)*a=3*(b+2*h*(c:ℚ)^2) := by exact_mod_cast ha
  unfold Row
  push_cast
  constructor
  · field_simp
  · field_simp
    linear_combination -(c:ℚ)*ha'

#print axioms row_integral
#print axioms row_lattice
#print axioms lattice_row

end ThreeCubesResearch.GUSplit
