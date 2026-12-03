import Mathlib

/-! Coordinates on the first cubic cover and finite certificates for the
one-place third-division criterion at level 57, total 3. -/
namespace ThreeCubesResearch.TotalThirdLocalChecks

theorem dual_lift_equation {F : Type*} [Field F] (u K x y r : F)
    (curve : y^2+u*x*y+K*y=x^3) (cube : r^3=y) (nz : r≠0) :
    (x/r)^3-r^3-u*(x/r)*r=K := by
  field_simp [nz]
  rw [←cube] at curve
  linear_combination -curve

theorem cube_ratio {F : Type*} [Field F] (B C : F) (nz : B≠0) :
    (∃ r : F,r^3=B^2*C) ↔ ∃ s : F,s^3=C/B := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨r/B,?_⟩
    field_simp [nz]
    linear_combination h
  · rintro ⟨s,h⟩
    refine ⟨s*B,?_⟩
    field_simp [nz] at h
    linear_combination h*B^2

def psi3 (x : ℤ) := 3*x^4+36*x^3-180*x^2+300*x
def division (x : ℤ) := (x+3)*(psi3 x)^2-
  (4*x^3+36*x^2-120*x+100)*(2*x^6+36*x^5-300*x^4+1000*x^3+6000*x-10000)
def extra (x : ℤ) := x^6+24*x^5+996*x^4-1240*x^3+6000*x^2-12000*x+10000
def lin (x : ℤ) := (x-5)*(x-2)*(x+10)
def derivative (x : ℤ) := ((x-2)*(x+10)+(x-5)*(x+10)+(x-5)*(x-2))*extra x+
  lin x*(6*x^5+120*x^4+3984*x^3-3720*x^2+12000*x-12000)

theorem factor (x : ℤ) : division x=lin x*extra x := by
  dsimp [division,psi3,lin,extra]
  ring

theorem hensel57 : (3:ℤ)^13∣division 2192 ∧ ¬(3:ℤ)^14∣division 2192 ∧
    (3:ℤ)^6∣derivative 2192 ∧ ¬(3:ℤ)^7∣derivative 2192 ∧
    psi3 5=3375 ∧ 4*(5:ℤ)^3+36*5^2-120*5+100=30^2 := by decide

theorem examples57 : (19:ℤ)^3+8^3+(-18)^3=3^3*57 ∧ (19:ℤ)+8-18=3*3 ∧
    (4:ℤ)^3+1^3+(-2)^3=57 ∧ (4:ℤ)+1-2=3 ∧ (9:ℤ)*57-3^3=2*3^5 := by decide

end ThreeCubesResearch.TotalThirdLocalChecks

#print axioms ThreeCubesResearch.TotalThirdLocalChecks.dual_lift_equation
#print axioms ThreeCubesResearch.TotalThirdLocalChecks.cube_ratio
#print axioms ThreeCubesResearch.TotalThirdLocalChecks.factor
#print axioms ThreeCubesResearch.TotalThirdLocalChecks.hensel57
#print axioms ThreeCubesResearch.TotalThirdLocalChecks.examples57
