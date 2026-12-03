import RadialOppositeSwitchPair

namespace ThreeCubesResearch.RadialHardLocalKummer

theorem rows :
    (43:ℤ)^6*2^3+4*(-1805)^3=2^3+4*1891^3 ∧
    (37:ℤ)^6*43^3+4*174263^3=43^3+4*174821^3 ∧
    (13:ℤ)^6*5^3+4*(-233)^3=5^3+4*517^3 := by decide

/-- Expansion in each branch of the three-integral smooth ray. -/
theorem hard_ray (l x t : ℤ) :
    x^3+(x+3*t)^3+(l*(2*x+3*t))^3 =
    (2+8*l^3)*x^3+9*(1+4*l^3)*x^2*t+27*(1+2*l^3)*x*t^2+27*(1+l^3)*t^3 := by ring

/-- The second factor in the local 2-descent has valuation one on the singular residue. -/
theorem singular_factor {R : Type*} [CommRing R] (r h : R) :
    (3*h-r)^2-r*(3*h-r)+r^2=3*(r^2-3*r*h+3*h^2) := by ring

/-- The cubic factorization read in the Kummer map at the local two-torsion point. -/
theorem factor_at_two_torsion {R : Type*} [CommRing R] (X r : R) :
    X^3+r^3=(X+r)*(X^2-r*X+r^2) := by ring

theorem local_classes :
    (1891:ℤ)%27=(2*14)%27 ∧ (174821:ℤ)%27=(43*20)%27 ∧
    (517:ℤ)%27=(5*17)%27 ∧
    (2+8*14^3:ℤ)%27=3 ∧ (2+8*20^3:ℤ)%27=12 ∧ (2+8*17^3:ℤ)%27=21 := by decide

theorem normalized_units :
    (-16*((1+4*14^3)/3):ℤ)%9=1 ∧ (-16*((1+4*20^3)/3):ℤ)%9=4 ∧
    (-16*((1+4*17^3)/3):ℤ)%9=7 ∧
    (4*4^2:ℤ)%9=1 ∧ (7*7^2:ℤ)%9=1 := by decide

end ThreeCubesResearch.RadialHardLocalKummer
#print axioms ThreeCubesResearch.RadialHardLocalKummer.rows
#print axioms ThreeCubesResearch.RadialHardLocalKummer.hard_ray
#print axioms ThreeCubesResearch.RadialHardLocalKummer.singular_factor
#print axioms ThreeCubesResearch.RadialHardLocalKummer.factor_at_two_torsion
#print axioms ThreeCubesResearch.RadialHardLocalKummer.local_classes
#print axioms ThreeCubesResearch.RadialHardLocalKummer.normalized_units
