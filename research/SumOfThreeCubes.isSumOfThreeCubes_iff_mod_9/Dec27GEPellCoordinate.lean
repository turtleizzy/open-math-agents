import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A chord over a quadratic base change, and a Pell parameter transfer. -/
namespace ThreeCubesResearch.Dec27GE.PellCoordinate

variable {K : Type*} [Field K]

theorem chebyshev (t d : K) (ht : t ≠ 0) :
    (t+d/t)^3-3*d*(t+d/t)=t^3+d^3/t^3 := by field_simp; ring

theorem transfer [CharZero K] (n s z w D d : K)
    (hn : 4*n=s^3+4*z^3-w*D^2) (hd : 3*s*d^2 = -w*D^2) :
    ((s+d)/2)^3+((s-d)/2)^3+z^3=n := by
  linear_combination hd/4-hn/4

theorem chord (n s z w D L q h : K)
    (ha : s^3+4*z^3+12*z*q-w*(D^2+q*L^2)=4*n)
    (hb : 12*z^2+4*q=2*w*D*L)
    (hh : 4*h=w*L^2-12*z) :
    s^3+4*(z+h)^3-w*(D+h*L)^2=4*n := by
  linear_combination ha + h*hb + (h^2-q)*hh

theorem mordell (n s z w D : K)
    (ha : s^3+4*z^3-w*D^2=4*n) :
    (4*w^2*D)^2=(4*w*z)^3+16*w^3*s^3-64*w^3*n := by
  linear_combination -16*w^3*ha

theorem pell [CharZero K] (n b c w t z D v : K)
    (hn : 4*n=(t^2*(t^2+b*t+c))^3+4*z^3-w*D^2)
    (hv : 3*v^2 = -w*(t^2+b*t+c)) (h : t*v ≠ 0) :
    ∃ x y : K, x^3+y^3+z^3=n := by
  refine ⟨_,_,transfer n _ z w D (-w*D/(3*t*v)) hn ?_⟩
  have ht := left_ne_zero_of_mul h
  have hv' := right_ne_zero_of_mul h
  field_simp
  linear_combination w*D^2*hv

end ThreeCubesResearch.Dec27GE.PellCoordinate

#print axioms ThreeCubesResearch.Dec27GE.PellCoordinate.chebyshev
#print axioms ThreeCubesResearch.Dec27GE.PellCoordinate.transfer
#print axioms ThreeCubesResearch.Dec27GE.PellCoordinate.chord
#print axioms ThreeCubesResearch.Dec27GE.PellCoordinate.mordell
#print axioms ThreeCubesResearch.Dec27GE.PellCoordinate.pell
