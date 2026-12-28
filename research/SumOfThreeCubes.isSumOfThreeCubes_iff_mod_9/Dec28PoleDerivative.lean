import Dec28PoleRoot

/-! An additional divisor that survives at a common zero of the derivative and coordinate factors. -/
namespace ThreeCubesResearch.Pole

variable {K : Type*} [CommRing K]

theorem jet {S W Z U ds dw dz : K}
    (cubic : S^3+3*S*W^2+4*Z^3=4*U)
    (tangent : S^2*ds+ds*W^2+2*S*W*dw+4*Z^2*dz=0) :
    (4*U-S^3)*dz+Z*S^2*ds=W*(3*S*W*dz-Z*ds*W-2*Z*S*dw) := by
  linear_combination Z*tangent-dz*cubic

theorem leading {A B C f da db dc df : K} (b : B=A*f) (c : 3*C= -(A*f^3))
    (b₁ : db=da*f+A*df) (c₁ : 3*dc= -(da*f^3+3*A*f^2*df)) :
    27*C^2*(B*dc-C*db)= -2*A^4*f^9*df := by
  rw [b,b₁]
  calc
    _ = (3*C)^2*((A*f)*(3*dc)-(3*C)*(da*f+A*df)) := by ring
    _ = _ := by rw [c,c₁]; ring

theorem order_defect {l p : ℤ}
    (h : l ≤ 4*l-10*p-1) : 10*p < 3*l := by omega

end ThreeCubesResearch.Pole
