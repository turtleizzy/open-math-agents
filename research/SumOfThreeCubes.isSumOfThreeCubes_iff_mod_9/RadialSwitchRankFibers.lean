import Mathlib.Tactic

namespace ThreeCubesResearch.RadialSwitchRankFibers

/-- A point of the variable-slope square cover above a fixed integer third coordinate. -/
theorem sextic_equation (u z s w D : ℚ) (hs : s*(u^2-5)=8*z)
    (hD : 3*s*w^2=4*D-s^3) :
    6*z*(w*(u^2-5))^2 = D*(u^2-5)^3-128*z^3 := by
  linear_combination ((u^2-5)^3/4)*hD -
    ((3*w^2*(u^2-5)^2+(s*(u^2-5))^2+8*z*s*(u^2-5)+(8*z)^2)/4)*hs

/-- The second elliptic quotient of the even sextic, away from `u=0`. -/
theorem complementary_quotient (u z D H : ℚ) (hu : u≠0)
    (h : 6*z*H^2=D*(u^2-5)^3-128*z^3) :
    6*z*(H/u^3)^2=D*(1-5/u^2)^3-128*z^3*(1/u^2)^3 := by
  field_simp [hu]
  linear_combination h

/-- The exceptional level for a multiple root at the origin. -/
theorem branch_degeneracy (n z : ℚ) :
    (n-z^3)*(-5)^3-128*z^3=0 ↔ 125*n = -3*z^3 := by constructor <;> intro h <;> linarith

/-- Good integral model at two for every odd twist of an integral-slope plane. -/
theorem dyadic_equation (X Y K n : ℤ) :
    (8*Y+4)^2-(4*X)^3+432*K*n^2 =
      16*(4*(Y^2+Y-X^3)+1+27*K*n^2) := by ring

theorem dyadic_integrality (J n : ℤ) (hn : n % 2=1) :
    (-27*(1+4*J^3)*n^2-1)%4=0 := by
  obtain ⟨q,hq⟩ : ∃ q : ℤ, n=2*q+1 := ⟨n/2, by omega⟩
  rw [hq]
  have heq : -27*(1+4*J^3)*(2*q+1)^2-1 =
      4*(-27*J^3*(2*q+1)^2-27*q^2-27*q-7) := by ring
  rw [heq, Int.mul_emod_right]

end ThreeCubesResearch.RadialSwitchRankFibers

#print axioms ThreeCubesResearch.RadialSwitchRankFibers.sextic_equation
#print axioms ThreeCubesResearch.RadialSwitchRankFibers.complementary_quotient
#print axioms ThreeCubesResearch.RadialSwitchRankFibers.branch_degeneracy
#print axioms ThreeCubesResearch.RadialSwitchRankFibers.dyadic_equation
#print axioms ThreeCubesResearch.RadialSwitchRankFibers.dyadic_integrality
