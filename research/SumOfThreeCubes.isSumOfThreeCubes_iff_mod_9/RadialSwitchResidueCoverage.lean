import RadialQuadraticPlaneSwitch
import Mathlib.Tactic.NormNum.Prime

namespace ThreeCubesResearch.RadialSwitchResidueCoverage

def K (j : ℤ) := 1+4*j^3

theorem extra_even_rows :
    (1111:ℤ)^6+4*581687^3=1+4*873707^3 ∧
    (17659:ℤ)^6+4*(-196437391)^3=1+4*10385579^3 ∧
    (2+8*873707^3:ℤ)%27=3 ∧ (2+8*10385579^3:ℤ)%27=12 ∧
    (1111:ℕ)=11*101 ∧ Nat.Prime 17659 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  norm_num

theorem extra_dyadic_rows :
    (2:ℤ)*43^6+(-1805)^3=2+1891^3 ∧
    (2:ℤ)*359^6+(-195755)^3=2*16^6+(-147665)^3 ∧
    (2+1891^3:ℤ)%27=3 ∧ (2*16^6+(-147665)^3:ℤ)%27=12 ∧
    (1891:ℤ)%7=1 ∧ (-147665:ℤ)%7=0 ∧ Nat.Prime 359 := by decide +kernel

/-- Two integral-lattice marks, with the first coordinate difference scaled by `a/b`. -/
theorem marked_identity (a b i j H V T : ℚ)
    (h : 2*b^6+i^3 = 2*a^6+j^3) (hV : b*V=a*T) :
    (b^2*H+V)^3+(b^2*H-V)^3+(i*H)^3 =
    (a^2*H+T)^3+(a^2*H-T)^3+(j*H)^3 := by
  linear_combination H^3*h+6*H*(b*V+a*T)*hV

theorem menu_factors :
    K 198=31*43*23293 ∧ K (-58)= -(3*157*1657) ∧
    K (-2482)= -(3*31*307*2142121) ∧
    K (-47998)= -(3*31*43*4177*4549*5821) := by decide

theorem tame_support :
    ∀ p ∈ ([31,43,157,307,1657,4177,4549,5821,23293,2142121] : List ℕ),
      Nat.Prime p ∧ p%3=1 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem three_units :
    (-16*(K (-58)/3))%9=1 ∧ (-16*(K (-2482)/3))%9=4 ∧
    (-16*(K (-47998)/3))%9=7 ∧ (-16*K 198)%9=2 := by decide

theorem square_cosets : ∀ u : Fin 9, u.val%3≠0 →
    (∃ t ∈ ([1,4,7] : List ℕ), (t*u.val^2)%9=7) ∧
    (∃ t ∈ ([1,4,7] : List ℕ), (t*u.val^2)%9=1) := by decide +kernel

end ThreeCubesResearch.RadialSwitchResidueCoverage
#print axioms ThreeCubesResearch.RadialSwitchResidueCoverage.extra_even_rows
#print axioms ThreeCubesResearch.RadialSwitchResidueCoverage.extra_dyadic_rows
#print axioms ThreeCubesResearch.RadialSwitchResidueCoverage.marked_identity
#print axioms ThreeCubesResearch.RadialSwitchResidueCoverage.menu_factors
#print axioms ThreeCubesResearch.RadialSwitchResidueCoverage.tame_support
#print axioms ThreeCubesResearch.RadialSwitchResidueCoverage.three_units
#print axioms ThreeCubesResearch.RadialSwitchResidueCoverage.square_cosets
