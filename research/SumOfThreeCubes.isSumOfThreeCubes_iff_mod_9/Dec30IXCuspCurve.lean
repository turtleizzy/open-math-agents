import Dec30IXCuspOdd

/-! The nonconstant polynomial obstruction for a smooth cubic square. -/
namespace ThreeCubesResearch.IX.Defect

section
variable {R : Type*} [CommRing R]

def g (a b c d z : R) := a*z^3+b*z^2+c*z+d
def dg (a b c z : R) := 3*a*z^2+2*b*z+c
def u (a b c d z : R) := 18*a^2*c*z-27*a^2*d-6*a*b^2*z+15*a*b*c-4*b^3
def v (a b c d z : R) :=
  -6*a^2*c*z^2+9*a^2*d*z+2*a*b^2*z^2-7*a*b*c*z+3*a*b*d-
     4*a*c^2+2*b^3*z+b^2*c

theorem bezout (a b c d z : R) :
    u a b c d z*g a b c d z+v a b c d z*dg a b c z=disc a b c d := by
  unfold u g v dg disc
  ring
end

open Polynomial

private theorem differential {a b c d : ℚ} {Z W : ℚ[X]}
    (h : W^2 = g (C a) (C b) (C c) (C d) Z) :
    2*W*derivative W = dg (C a) (C b) (C c) Z*derivative Z := by
  have he := congrArg derivative h
  unfold g at he
  simp only [map_add,derivative_pow,derivative_mul,derivative_C] at he
  unfold dg
  push_cast at he
  simp only [map_ofNat] at he
  linear_combination he


private theorem deg_g {a b c d : ℚ} {Z : ℚ[X]}
    (ha : a ≠ 0) (hz : Z.natDegree ≠ 0) :
    (g (C a) (C b) (C c) (C d) Z).natDegree=3*Z.natDegree := by
  have h : (C b*Z^2 + (C c*Z + C d)).natDegree < (C a*Z^3).natDegree := by
    have h₁ := natDegree_add_le (C b*Z^2) (C c*Z+C d)
    rw [natDegree_add_C] at h₁
    have h₂ := natDegree_C_mul_le b (Z^2)
    rw [natDegree_pow] at h₂
    have h₃ := natDegree_C_mul_le c Z
    rw [natDegree_C_mul ha,natDegree_pow]
    omega
  unfold g
  rw [add_assoc,add_assoc, natDegree_add_eq_left_of_natDegree_lt h,
    natDegree_C_mul ha,natDegree_pow]

theorem curve {a b c d : ℚ} {Z W : ℚ[X]} (ha : a ≠ 0)
    (hd : disc a b c d ≠ 0)
    (h : W^2 = g (C a) (C b) (C c) (C d) Z) :
    Z.natDegree=0 := by
  by_contra hz
  have hd' : C (disc a b c d) = disc (C a) (C b) (C c) (C d) := by
    simp [disc,map_ofNat]
  have hdiv : W ∣ C (disc a b c d)*derivative Z := by
    rw [hd', ←bezout _ _ _ _ Z, ←h, add_mul, mul_assoc (v _ _ _ _ _), ←differential h]
    exact ⟨u (C a) (C b) (C c) (C d) Z*W*derivative Z+
      v (C a) (C b) (C c) (C d) Z*2*derivative W, by ring⟩
  have hdeg := natDegree_le_of_dvd hdiv
    (mul_ne_zero (C_ne_zero.mpr hd) (derivative_ne_zero.mpr hz))
  rw [natDegree_C_mul hd] at hdeg
  have hgt := natDegree_derivative_lt hz
  have hh := congrArg natDegree h
  rw [natDegree_pow,deg_g ha hz] at hh
  omega

#print axioms bezout
#print axioms curve

end ThreeCubesResearch.IX.Defect
