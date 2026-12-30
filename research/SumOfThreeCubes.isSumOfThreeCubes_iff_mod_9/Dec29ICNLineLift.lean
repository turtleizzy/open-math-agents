import Dec29ICNLine

/-! Normal form of the rational split-line transformation. -/

namespace ThreeCubesResearch.ICN.Line

variable {R : Type*} [CommRing R]

def level (x y z : R) := 2 * x ^ 3 + 2 * y ^ 3 - 3 * x * y * (x+y) + z ^ 3
def total (x y z : R) := x ^ 3 + y ^ 3 + z ^ 3

theorem lift_level (x y z : R) :
    (x+y) * (x-2*y) * ((x+y)+(x-2*y)) = level x y z + (-z)^3 ∧
    4 * level x y z = -(x+y)^3 + 9*(x+y)*(x-y)^2 + 4*z^3 := by
  unfold level
  constructor <;> ring

theorem lift_output {x y z l : R} (he : l * total x y z = 3*x*y*(x+y)) :
    total (x+y-l*x) (x+y-l*y) ((1-l)*z) = level x y z := by
  unfold total level at *
  linear_combination (3-3*l+l^2)*(-he)

theorem lift_coordinates {x y z l : R} (he : l * total x y z = 3*x*y*(x+y)) :
    let a := x+y
    let b := x-2*y
    let c := -z
    let q := quad a b
    let D := denom q 1 c a
    D = -9*total x y z ∧ D*(x+y-l*x) = a*left a b c ∧
    D*(x+y-l*y) = a*right a b c ∧ D*((1-l)*z) = third q (level x y z) c a := by
  dsimp only
  unfold denom quad left right level third total at *
  refine ⟨by ring,?_,?_,?_⟩
  · linear_combination 9*x*he
  · linear_combination 9*y*he
  · linear_combination 9*z*he

theorem lift_relations {x y z l : R} (he : l * total x y z = 3*x*y*(x+y)) :
    let s := x+y
    let d := x-y
    let n := level x y z
    3*total x y z = n + s^3 + 2*z^3 ∧
    l * (n+s^3+2*z^3) = 2*s^3 + z^3 - n ∧
    (2*l-1)*z^3 = (2-l)*s^3 - n*(1+l) ∧
    3*(2*l-1)*s*d^2 = (2*l-3)*s^3 + 4*n*l ∧
    4*n*l^3 = s*(3*(2*l-1)*(l*d)^2 - (2*l-3)*(l*s)^2) := by
  dsimp only
  unfold level total at *
  refine ⟨by ring,?_,?_,?_,?_⟩
  · linear_combination 3*he
  · linear_combination 3*he
  · linear_combination -4*he
  · linear_combination 4*l^2*he

#print axioms lift_level
#print axioms lift_output
#print axioms lift_coordinates
#print axioms lift_relations

end ThreeCubesResearch.ICN.Line
