import Dec30NXKappa

/-! The third point of a toric secant and three product identities, including tangent multiplicities. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

def edge (a b c d u v w s : ℤ) := u*b*c+a*v*c+a*b*w-3*d^2*s
def out (E J x y : ℤ) := E*y-J*x

variable {n a b c d u v w s E J : ℤ}

theorem line (p : Row n a b c d) (q : Row n u v w s)
    (e : E=edge a b c d u v w s) (j : J=edge u v w s a b c d) :
    Row ((E-J)*n) (out E J a u) (out E J b v) (out E J c w) (out E J d s) := by
  constructor
  · unfold out
    linear_combination E*q.level-J*p.level
  unfold out
  unfold edge at e j
  linear_combination E^3*q.cube-J^3*p.cube-E*J^2*e+E^2*J*j

theorem factors (p : Row n a b c d) (q : Row n u v w s)
    (e : E=edge a b c d u v w s) (j : J=edge u v w s a b c d) :
    a*u*out E J a u=(d*u-a*s)^3 ∧
    b*v*out E J b v=(d*v-b*s)^3 ∧
    c*w*out E J c w=(d*w-c*s)^3 := by
  rw [e,j]
  unfold out edge
  refine ⟨?_,?_,?_⟩
  · linear_combination u^3*p.cube-a^3*q.cube
  · linear_combination v^3*p.cube-b^3*q.cube
  linear_combination w^3*p.cube-c^3*q.cube

theorem down {A B C D : ℤ} (p : Row n a b c d) (q : Row n u v w s)
    (e : E=edge a b c d u v w s) (j : J=edge u v w s a b c d)
    (ne : E≠J)
    (ea : out E J a u=(E-J)*A) (eb : out E J b v=(E-J)*B)
    (ec : out E J c w=(E-J)*C) (ed : out E J d s=(E-J)*D) :
    Row n A B C D := by
  have z := line p q e j
  rw [ea,eb,ec,ed] at z
  have nz := sub_ne_zero.mpr ne
  constructor
  · apply mul_left_cancel₀ nz
    linear_combination z.level
  apply mul_left_cancel₀ (pow_ne_zero 3 nz)
  linear_combination z.cube

#print axioms line
#print axioms factors
#print axioms down
end Toric

end ThreeCubesResearch.NX
