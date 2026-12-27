import Dec26FlexSplit

/-! The two linear coordinates of the flex transfer have the same
positive definite norm. This gives a rational inverse and a quartic
with square leading values at zero. -/

namespace ThreeCubesResearch.GUFlex
open Flex

structure Join (h g c v k w : ℚ) : Prop where
  first : c-gap k w=h
  second : cubeDiff c k w=g
  third : splitDiff c k w=v

def norm (x y : ℚ) := x^2+x*y+y^2
def root (c k w : ℚ) := c+2*k*(w-2*k)

variable {h g c v k w : ℚ}

theorem Join.equation (j : Join h g c v k w) :
    4*c^3-v^2=4*h^3+3*g^2 := by
  rw [←j.third,bridge,j.first,j.second]

theorem Join.linear (j : Join h g c v k w) :
    (c+h)*w+h*(2*k)= -g ∧ (c-h)*w+(2*c+h)*(2*k)=v := by
  rw [←j.first,←j.second,←j.third]
  unfold cubeDiff splitDiff gap
  constructor <;> ring

theorem Join.invert (j : Join h g c v k w) :
    2*norm c h*w= -(2*c+h)*g-h*v ∧
    2*norm c h*(2*k)=(c-h)*g+(c+h)*v := by
  obtain ⟨x,y⟩ := j.linear
  unfold norm
  constructor
  · linear_combination (2*c+h)*x-h*y
  · linear_combination (c+h)*y-(c-h)*x

theorem reverse (nv : norm c h≠0) (eq : 4*c^3-v^2=4*h^3+3*g^2)
    (ix : 2*norm c h*w= -(2*c+h)*g-h*v)
    (iy : 2*norm c h*(2*k)=(c-h)*g+(c+h)*v) :
    Join h g c v k w := by
  have ne : 2*norm c h≠0 := mul_ne_zero (by norm_num) nv
  have x : (c+h)*w+h*(2*k)= -g := by
    apply mul_left_cancel₀ ne
    unfold norm at *
    linear_combination (c+h)*ix+h*iy
  have y : (c-h)*w+(2*c+h)*(2*k)=v := by
    apply mul_left_cancel₀ ne
    unfold norm at *
    linear_combination (c-h)*ix+(2*c+h)*iy
  have j : c-gap k w=h := by
    apply mul_left_cancel₀ (mul_ne_zero (show (4:ℚ)≠0 by norm_num) nv)
    unfold norm gap
    linear_combination eq - 3*((c+h)*w+h*(2*k)-g)*x -
      ((c-h)*w+(2*c+h)*(2*k)+v)*y
  refine ⟨j,?_,?_⟩
  · unfold cubeDiff
    linear_combination ( -w-2*k)*j-x
  · unfold splitDiff
    unfold gap at j
    linear_combination ( -w+2*k)*j+y

theorem Join.quartic (j : Join h g c v k w) :
    (root c k w)^2=h^2-4*w*g-6*h*w^2-3*w^4 := by
  rw [←j.first,←j.second]
  unfold root cubeDiff gap
  ring

theorem Join.polynomial (j : Join h g c v k w) :
    w*(2*k)^2+(h+w^2)*(2*k)+w^3+2*h*w+g=0 := by
  rw [←j.first,←j.second]
  unfold cubeDiff gap
  ring

theorem Join.cleared (j : Join h g c v k w) :
    w^2*c= -h*(w^2+w*(2*k))-g*w := by
  linear_combination w*j.linear.1

#print axioms Join.invert
#print axioms reverse
#print axioms Join.quartic
#print axioms Join.polynomial

end ThreeCubesResearch.GUFlex
