import Dec27IDTotalFlex

/-! Algebraic local charts for a prescribed input denominator. -/
namespace ThreeCubesResearch.ID.TotalDen

variable {K : Type*} [Field K]

theorem denominator_chart (d l m s x : K) (h : 1-d^3*l*m^2≠0) :
    let z := (2*(1-d*m)*s-(l-m)*x)/(1-d^3*l*m^2)
    let y := 2*d*s-d^3*l*m*z-x
    (x+y+d^3*l*m*z=2*d*s) ∧ l*x+m*y+z=2*s := by
  dsimp only
  refine ⟨by ring,?_⟩
  linear_combination div_mul_cancel₀ (2*(1-d*m)*s-(l-m)*x) h

theorem auxiliary_chart (d e s c : K) (hd : d≠0) (he : e≠0) (h : e-d≠0) :
    let a := (2*d*(e-1)*s+d*(1-d*e^2)*c)/(e-d)
    let b := (2*e*(1-d)*s+e*(d^2*e-1)*c)/(e-d)
    (a+b+c=2*s) ∧ a/d+b/e+d*e*c=2*s := by
  dsimp only
  constructor <;> field_simp <;> ring

theorem old_mark (d l m s : K) (h : 1-d^3*l^2*m≠0) :
    let x := 2*d*(1-d^2*l*m)*s/(1-d^3*l^2*m)
    let z := 2*s-l*x
    (x+0+d^3*l*m*z=2*d*s) ∧ l*x+m*0+z=2*s := by
  dsimp only
  exact ⟨by field_simp; ring,by ring⟩

theorem low_unit {R : Type*} [CommRing R] (s c : R) :
    (s^3-3*(4*s+13*c)*(-2*s-14*c)*c=s^3+24*s^2*c+246*s*c^2+546*c^3) ∧
    (s^3-3*(2*s-5*c)*(4*c)*c=s^3-24*s*c^2+60*c^3) ∧
    (s^3-3*(2*s)*(-c)*c=s^3+6*s*c^2) := by
  exact ⟨by ring,by ring,by ring⟩

theorem at_three (s : ℤ) :
    27∣(3*s)^3-24*(3*s)+60-(9*s+6) := by
  exact ⟨s^3-3*s+2,by ring⟩

theorem prime_seven : ∀ n : ZMod 7, n≠0 → ∃ s x : ZMod 7,
    x≠0 ∧ s^3-6*s*x^2+6*x^3=n := by decide +kernel

#print axioms denominator_chart
#print axioms auxiliary_chart
#print axioms old_mark
#print axioms low_unit
#print axioms at_three
#print axioms prime_seven
end ThreeCubesResearch.ID.TotalDen
