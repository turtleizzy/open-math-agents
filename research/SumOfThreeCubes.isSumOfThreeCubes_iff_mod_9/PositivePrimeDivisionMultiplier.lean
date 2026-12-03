import Mathlib

/-! The integral binary cubic specializing to three times a prime. -/
namespace ThreeCubesResearch.PositivePrimeDivisionMultiplier
variable {R : Type*} [CommRing R]

def F (C h j : R) := 9*h^3+9*h^2*j+3*h*j^2+C*j^3

theorem on_level (C h j : R) :
    3*F C h j=(3*h+j)^3+(3*C-1)*j^3 := by
  dsimp [F]; ring

theorem center (C : R) : F C 1 0=9 ∧ F C 0 1=C := by
  simp [F]

theorem at_three (C h j : R) :
    F C h j=C*j^3+3*(3*h^3+3*h^2*j+h*j^2) := by
  dsimp [F]; ring

theorem at_seven (r : ZMod 7) : ∃ z j : ZMod 7, z^3+2*j^3=3*r := by
  revert r; decide

theorem at_seven_unit (r : ZMod 7) (hr : r≠0) :
    (∃ z j : ZMod 7, j≠0 ∧ z^3+j^3=3*r) ↔ r≠1 ∧ r≠ -1 := by
  revert hr r; decide

def U (t : R) := 4844+3124*t+251*t^2
def V (t : R) := 5768+5848*t+1682*t^2
def C₇ (t : R) := 1004+3124*t+1211*t^2
def D₇ (t : R) := 6728+5848*t+1442*t^2
def mass (t : R) := U t^3+V t^3

theorem equal_seven (t : R) : mass t=C₇ t^3+D₇ t^3 := by
  dsimp [mass,U,V,C₇,D₇]; ring

theorem content_seven : Int.gcd (mass (0:ℤ)) (mass (1:ℤ))=7 := by
  decide

theorem seed_seven :
    U (0:ℤ)=7*4*173 ∧ V (0:ℤ)=7*4*206 ∧
    C₇ (0:ℤ)=4*251 ∧ D₇ (0:ℤ)=4*1682 ∧
    ((8*173:ZMod 9)^3+(8*206:ZMod 9)^3)=2 ∧
    ((8*173:ZMod 7)^3+(8*206:ZMod 7)^3)= -2 ∧
    ((8*251:ZMod 7)≠0 ∧ (8*1682:ZMod 7)≠0) := by decide

theorem scaled_units_seven (r : ZMod 7) (hr : r≠0) :
    ∃ z j : ZMod 7, j≠0 ∧ z^3-2*j^3=3*r := by
  revert hr r; decide

#print axioms equal_seven
#print axioms content_seven
#print axioms seed_seven
#print axioms scaled_units_seven
#print axioms on_level
#print axioms center
#print axioms at_three
#print axioms at_seven
#print axioms at_seven_unit
end ThreeCubesResearch.PositivePrimeDivisionMultiplier
