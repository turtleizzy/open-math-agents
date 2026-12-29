import Dec26RSSaturation
import Mathlib.LinearAlgebra.CrossProduct

/-! Rank-one conjugation and the primitive trace construction.
The local calculation uses the cyclic basis in descending power order. -/
namespace ThreeCubesResearch.RaySufficiency.Primitive
open Matrix Saturation

variable {R : Type*} [CommRing R]

def part (V : MatR R) (e : Fin 3 → R) : MatR R :=
  vecMulVec e (e ⨯₃ (V *ᵥ e))

def direction (V : MatR R) (e : Fin 3 → R) : MatR R :=
  V * part V e - part V e * V

theorem vanishing (V : MatR R) (e : Fin 3 → R) :
    part V e * part V e = 0 ∧ part V e * V * part V e = 0 := by
  constructor
  · unfold part
    rw [vecMulVec_mul_vecMulVec, dotProduct_comm, dot_self_cross,
      zero_smul, vecMulVec_zero]
  · unfold part
    rw [mul_assoc, mul_vecMulVec, vecMulVec_mul_vecMulVec, dotProduct_comm,
      dot_cross_self, zero_smul, vecMulVec_zero]

theorem conjugate (V : MatR R) (e : Fin 3 → R) (t : R) :
    (1 - t • part V e) * (1 + t • part V e) = 1 ∧
    (1 + t • part V e) * (1 - t • part V e) = 1 ∧
    (1 - t • part V e) * V * (1 + t • part V e) =
      V + t • direction V e := by
  obtain ⟨h, h'⟩ := vanishing V e
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm,
      h, smul_zero, smul_zero, add_zero, add_sub_cancel_right]
  · rw [add_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm,
      h, smul_zero, smul_zero, sub_zero, sub_add_cancel]
  · rw [sub_mul, one_mul, mul_add, mul_one, sub_mul, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, h', smul_zero, smul_zero,
      sub_zero, direction, smul_sub, sub_add_eq_add_sub, add_sub_assoc]

def cyclic (n d : R) : MatR R := !![0,1,0; 0,0,1; n*d^3,0,0]

def first (c r n : R) : MatR R :=
  !![-r,-r^2,c^3*n-r^3; 1,2*r,2*r^2; 0,-1,-r]

def rest (c r n d : R) : MatR R :=
  !![c^2*n+2*c*d*n*r^2,-2*c^2*n*r,0;
     d^2*n*r^3,c^2*n-c*d*n*r^2,c^2*n*r;
     c^2*d^3*n^2*r-3*c*d*n-d^2*n*r^2,-c^3*d^2*n^2,-2*c^2*n-c*d*n*r^2]

set_option maxHeartbeats 1200000 in
theorem local_direction (c r n d : R) :
    direction (cyclic n d) ![c,r*d,-d] =
      d^2 • (c • cyclic n d + d • first c r n + d^2 • rest c r n d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [direction, part, Matrix.sub_apply, mul_apply, mulVec, vecMulVec_apply,
      cross_apply, dotProduct, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] <;> simp [cyclic, first, rest] <;> ring

set_option maxHeartbeats 1000000 in
theorem small_values (x y z : R) :
    (direction (net x y z) ![1,0,0] * net 0 0 1).trace = -(x+y)^2 ∧
    (direction (net x y z) ![0,1,0] * net 0 0 1).trace = x^2-x*y+y^2 ∧
    (direction (net x y z) ![1,1,0] * net 0 1 0).trace =
      3*(2*x^2+3*x*y-2*x*z-z^2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [trace_fin_three, direction, part, Matrix.sub_apply, mul_apply, mulVec,
      vecMulVec_apply, cross_apply, dotProduct, Fin.sum_univ_three] <;> simp [net] <;> ring

def fourth (o : R) : MatR R := !![-2,o,2*o; 2*o+2,1,1; o+1,1,1]

theorem extension_det (x y z a o : R) (ho : o^2+o+1=0) :
    (net x y z + a • fourth o).det =
    (x+o^2*y+o*z-a)^3 - 3*(x+o^2*y)*(x+o*z)*(o^2*y+o*z) := by
  simp [det_fin_three, net, fourth]
  linear_combination (6*x*y*a-4*x*a^2-y^3*o^4+y^3*o^3-y^3*o+y^3+
    3*y^2*a*o^2-3*y^2*a*o+6*y*z*a*o-6*y*z*a-4*y*a^2-z^3*o+z^3+
    3*z^2*a-z*a^2+a^3)*ho

#print axioms vanishing
#print axioms conjugate
#print axioms local_direction
#print axioms small_values
#print axioms extension_det
end ThreeCubesResearch.RaySufficiency.Primitive
