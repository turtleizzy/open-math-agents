import Dec27MxProduct

/-! Kernel computations distinguishing a point on the intermediate cubic
from a point with the required divisibility. -/
namespace ThreeCubesResearch.GUCone.Approx

theorem example_level_three :
    T 3 (-2567) 657 (-20)=0 ∧
    Denom 3 (-2567) 657 (-20) 151 7 (-157) (-104) ∧
    ¬(657+(-20:ℤ)^2)∣-2567 ∧
    T 3 (-2) 0 1=0 ∧ (0+(1:ℤ)^2)∣-2 := by
  refine ⟨?_,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    norm_num [T,Int.isCoprime_iff_gcd_eq_one, Int.gcd]

theorem example_split_denominator :
    T 114 (-2648838454) (-3288738) 2993=0 ∧
    Denom 114 (-2648838454) (-3288738) 2993 199 28489 71956831 (-62774026) ∧
    (28489:ℤ)=31*919 ∧
    (31:ℤ)∣-3288738+2993^2 ∧ ¬(31:ℤ)∣-2648838454 ∧
    (919:ℤ)∣-3288738+2993^2 ∧ ¬(919:ℤ)∣-2648838454 := by
  refine ⟨?_,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [T,Int.isCoprime_iff_gcd_eq_one, Int.gcd]

theorem example_scaled :
    (-71956831:ℤ)^3+(28489*2993)^3+(-62774026)^3=28489^3*114 :=
  example_split_denominator.2.1.cube.1

#print axioms example_level_three
#print axioms example_scaled
end ThreeCubesResearch.GUCone.Approx
