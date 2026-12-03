import SylvesterIntegralCoordinate

/-! Integral switches from a signed-prime mark, and total divisor bounds for two
moving choices of the pair sums.  The algebraic identities also apply to composites. -/
namespace ThreeCubesResearch.SylvesterDifferentFiber

theorem seed_seven (t : ℤ) :
    (t+2)^3+(8*t-2)^3+(6*t-1)^3+(-9*t+2)^3=18*t+7 := by ring

theorem seed_eight (u : ℤ) :
    (23-2*u)^3+(3*u-30)^3+(2*u-14)^3+(26-3*u)^3=18*u-1 := by ring

/-- Update the two differences by a Pell unit, retaining integral coordinates. -/
theorem pell_step (a b c e r s : ℤ)
    (unit : r^2+r=(a+b)*(-c-e)*s^2) :
    (a+r*(a-b)+(-c-e)*s*(c-e))^3+
    (b-r*(a-b)-(-c-e)*s*(c-e))^3+
    (c+(a+b)*s*(a-b)+r*(c-e))^3+
    (e-(a+b)*s*(a-b)-r*(c-e))^3=a^3+b^3+c^3+e^3 := by
  linear_combination 3*((a+b)*(a-b)^2+(c+e)*(c-e)^2)*unit

/-- A prescribed marked coordinate has two other integer partners on the
chosen plane exactly when the difference square exists with the proper parity. -/
theorem switch_iff (p z d h : ℤ) :
    (∃ a b : ℤ, a+b=d ∧ a^3+b^3+(z-h)^3=p+z^3) ↔
      ∃ v : ℤ, 2∣d+v ∧ 3*d*v^2=4*p-d^3+h^3+3*h*(2*z-h)^2 := by
  constructor
  · rintro ⟨a,b,rfl,hit⟩
    exact ⟨a-b,⟨a,by ring⟩,by linear_combination 4*hit⟩
  · rintro ⟨v,⟨a,ha⟩,hit⟩
    refine ⟨a,d-a,by ring,?_⟩
    have hv : v=2*a-d := by omega
    rw [hv] at hit
    linarith only [hit]

theorem seven_divisor (N z t a b : ℤ) (mark : N=18*t+7+z^3)
    (sum : a+b=9*t) (hit : a^3+b^3+(z-(3*t-1))^3=N) : t∣(N+1)*(N-8) := by
  have hb : b=9*t-a := by omega
  rw [hb,mark] at hit
  let w := -(9*a^2+234*t^2+t*(-81*a+9*z+9)-3*z^2-6*z-9)
  have hw : (z+2)*(z-1)=t*w := by dsimp [w]; linarith only [hit]
  refine ⟨18*(18*t+2*z^3+7)+w*(z^2-2*z+4)*(z^2+z+1),?_⟩
  rw [mark];linear_combination (z^2-2*z+4)*(z^2+z+1)*hw

theorem eight_divisor (N z d a b : ℤ) (mark : N=18*d+125+z^3)
    (sum : a+b=d) (hit : a^3+b^3+(z-(d-5))^3=N) : d∣5*N*(N-125) := by
  have hb : b=d-a := by omega
  rw [hb,mark] at hit
  let w := -(a^2+d*(-a+z+5)-z^2-10*z-31)
  have hw : 5*z*(z+5)=d*w := by dsimp [w]; linarith only [hit]
  refine ⟨90*(18*d+2*z^3+125)+w*z^2*(z^2-5*z+25),?_⟩
  rw [mark];linear_combination z^2*(z^2-5*z+25)*hw

theorem marked_43 :
    (7/2:ℚ)^3+(1/2:ℚ)^3+16^3=4139 ∧
    (4:ℤ)^3+11^3+14^3=4139 := by norm_num

theorem marked_71 :
    (197/43:ℚ)^3+(-126/43:ℚ)^3+18^3=5903 ∧
    (-6:ℤ)^3+15^3+14^3=5903 := by norm_num

end ThreeCubesResearch.SylvesterDifferentFiber
#print axioms ThreeCubesResearch.SylvesterDifferentFiber.seed_seven
#print axioms ThreeCubesResearch.SylvesterDifferentFiber.seed_eight
#print axioms ThreeCubesResearch.SylvesterDifferentFiber.pell_step
#print axioms ThreeCubesResearch.SylvesterDifferentFiber.switch_iff
#print axioms ThreeCubesResearch.SylvesterDifferentFiber.seven_divisor
#print axioms ThreeCubesResearch.SylvesterDifferentFiber.eight_divisor
#print axioms ThreeCubesResearch.SylvesterDifferentFiber.marked_43
#print axioms ThreeCubesResearch.SylvesterDifferentFiber.marked_71
