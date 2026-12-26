import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Algebra and valuation comparisons for the binary linear lift. -/

namespace ThreeCubesResearch.RaySufficiency.LinearPencil

/-- At a tangent, C(P)^2 C(Q) is the negative of an explicit norm.
Here C(P) = b+w*c, C(W) = s+w*t, and Q is the third intersection
in the unscaled coordinates of TangentPencil.third. -/
theorem tangent_norm {L : Type*} [CommRing L] (a b c d r s t u n w : L)
    (hw : w^3=1)
    (hP : a^3+b^3+c^3-n*d^3=0)
    (hT : a^2*r+b^2*s+c^2*t-n*d^2*u=0) :
    ((s+w*t)*a-(b+w*c)*r)^3-n*((s+w*t)*d-(b+w*c)*u)^3 =
    -(b+w*c)^2*((b+w*c)*(r^3+s^3+t^3-n*u^3) -
      3*(s+w*t)*(r^2*a+s^2*b+t^2*c-n*u^2*d)) := by
  linear_combination (s+w*t)^3*hP - 3*(s+w*t)^2*(b+w*c)*hT - (b*t-c*s)^3*hw

/-- A common coefficient scaling of a linear form is controlled by one
evaluation of minimal valuation at a prescribed exponent for y. -/
theorem calibrate {a b v j scale : ℤ}
    (h : v = min a (b+j)) (he : 0 ≤ scale+v) :
    0 ≤ scale+a ∧ 0 ≤ (scale+b)+j := by omega

/-- The sum of three conjugate valuations specifies all of them
when the common upper bounds have at most one positive coordinate. -/
theorem isolated {a b c x y z i j k : ℤ}
    (ha : 0 ≤ a ∧ a ≤ i) (hb : 0 ≤ b ∧ b ≤ j) (hc : 0 ≤ c ∧ c ≤ k)
    (hx : 0 ≤ x ∧ x ≤ i) (hy : 0 ≤ y ∧ y ≤ j) (hz : 0 ≤ z ∧ z ≤ k)
    (hij : i = 0 ∨ j = 0) (hjk : j = 0 ∨ k = 0) (hki : k = 0 ∨ i = 0)
    (hs : a+b+c = x+y+z) : a=x ∧ b=y ∧ c=z := by omega

#print axioms tangent_norm
#print axioms calibrate
#print axioms isolated
end ThreeCubesResearch.RaySufficiency.LinearPencil
