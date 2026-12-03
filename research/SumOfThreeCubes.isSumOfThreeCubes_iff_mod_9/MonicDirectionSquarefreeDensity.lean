import MonicDirectionClassDensity

/-! Algebra for the local squarefree sieve on each residual discriminant. -/
namespace ThreeCubesResearch.MonicDirectionSquarefreeDensity

open MonicLineCubicFields MonicDirectionClassDensity

variable {R : Type*} [CommRing R]

def residualQ (r v t : R) := t^2-8*r*v

theorem reduce_level (r v t : R) :
    8*level r v t = t^2*(2*t+3*(r+v))+(6*t-3*(r+v))*residualQ r v t := by
  unfold level residualQ; ring

theorem reduced_branch (r v t : R) :
    4*residualQ r v t-(2*t-3*(r+v))*(2*t+3*(r+v)) =
      9*r^2-14*r*v+9*v^2 := by unfold residualQ; ring

theorem reduced_branch_disc (u : R) :
    (-14*u)^2-4*9*(9*u^2) = -128*u^2 := by ring

theorem axis_values (s : R) : residualQ 0 s s=s^2 ∧
    residualQ s 0 s=s^2 ∧ residualQ s s s = -7*s^2 := by
  unfold residualQ; exact ⟨by ring, by ring, by ring⟩

theorem tangent_lift (p r v a : ℤ) :
    p^2 ∣ 8*level r v (p*a)+3*(r+v)*residualQ r v (p*a)
    -6*p*a*residualQ r v (p*a) := by
  refine ⟨a^2*(2*(p*a)+3*(r+v)), ?_⟩
  unfold level residualQ; ring

theorem squarefree_branch_lift {p r v a d : ℤ}
    (hq : residualQ r v (p*a)=p*d) :
    p^2 ∣ 8*level r v (p*a)+3*(r+v)*p*d := by
  refine ⟨a^2*(2*(p*a)+3*(r+v))+6*a*d, ?_⟩
  rw [reduce_level, hq]; ring

theorem infinitesimal {p s t j u w : R} (hp : p^2=0) :
    u*(1+p*s)^2+w*(p*j)^2 = u+p*(2*u*s) ∧
    2*u*(1+p*s)*(p*t)+2*w*(p*j)*(1-p*s) = p*(2*u*t+2*w*j) ∧
    u*(p*t)^2+w*(1-p*s)^2=w+p*(-2*w*s) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (u*s^2+w*j^2)*hp
  · linear_combination (2*u*s*t-2*w*j*s)*hp
  · linear_combination (u*t^2+w*s^2)*hp

#print axioms reduce_level
#print axioms reduced_branch
#print axioms reduced_branch_disc
#print axioms axis_values
#print axioms tangent_lift
#print axioms squarefree_branch_lift
#print axioms infinitesimal

end ThreeCubesResearch.MonicDirectionSquarefreeDensity
