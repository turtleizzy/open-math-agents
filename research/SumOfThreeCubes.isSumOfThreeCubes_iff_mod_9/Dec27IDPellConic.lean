import Mathlib

/-! An affine line in the cubic coefficient space produces a conic
whose reciprocal parameter lies on a Pell equation. -/
namespace ThreeCubesResearch.ID.PellSparse

theorem row {n r a u s y : ℚ} (hu : u^3=3*n*r*u+n*(n+r^3))
    (hy : 3*y^2+s^2+2*s*(a+2*r^2)=3*(a^2-4*n*r)) :
    (u+a)*(u^2+(s-a)*u+((s-a)^2+3*y^2)/4)=
      s*(u^2-r^2*u-a^2-a*r^2)+(a^3-3*n*r*a+n*(n+r^3)) := by
  linear_combination hu+((u+a)/4)*hy

theorem reciprocal {n r a s y X Y : ℚ} (hs : s*X=1) (hY : Y=y*X)
    (hy : 3*y^2+s^2+2*s*(a+2*r^2)=3*(a^2-4*n*r)) :
    3*Y^2+1+2*(a+2*r^2)*X=3*(a^2-4*n*r)*X^2 := by
  rw [hY]
  linear_combination X^2*hy - (s*X+1+2*(a+2*r^2)*X)*hs

theorem pell {n r a X Y : ℚ}
    (h : 3*Y^2+1+2*(a+2*r^2)*X=3*(a^2-4*n*r)*X^2) :
    (3*(a^2-4*n*r)*X-(a+2*r^2))^2-(a^2-4*n*r)*(3*Y)^2 =
      4*(a^2+a*r^2+r^4-3*n*r) := by
  linear_combination (-3*(a^2-4*n*r))*h

#print axioms row
#print axioms reciprocal
#print axioms pell
end ThreeCubesResearch.ID.PellSparse
