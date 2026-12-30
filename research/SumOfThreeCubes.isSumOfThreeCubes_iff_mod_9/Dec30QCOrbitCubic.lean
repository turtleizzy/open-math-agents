import Dec30QCOrbitRow

/-! The cubic norm of the last row is a signed cyclic determinant. -/
namespace ThreeCubesResearch.QC

namespace Sim
open NormGrid FX.Unitary Matrix

variable {R : Type*} [CommRing R]

variable {w z x n b B e : R} {T : Mat R}

def orbit (D Y : Mat R) : Mat R :=
  Matrix.of ![D 2,(D*Y) 2,(D*Y*Y) 2]

theorem transport {Y Z : Mat R} (h : T*Y=Z*T) :
    orbit T Y = orbit 1 Z * T := by
  have hh : T*Y*Y=Z*Z*T := by rw [h,Matrix.mul_assoc,h,Matrix.mul_assoc]
  unfold orbit
  rw [hh,h,Matrix.one_mul]
  ext i j
  fin_cases i <;> simp [mul_apply,Fin.sum_univ_three]

theorem cubic (he : T*X n=M w z x b B e*T) :
    N n (row T) = e^2*b*T.det := by
  have a : (orbit T (X n)).det = -N n (row T) := by
    simp [orbit,X,mul_apply,Fin.sum_univ_three,det_fin_three,N,row]
    ring
  have c : (orbit 1 (M w z x b B e)).det = -(e^2*b) := by
    simp [orbit,M,det_fin_three]
    ring
  rw [transport he,det_mul,c] at a
  linear_combination a

#print axioms transport
#print axioms cubic

end Sim

end ThreeCubesResearch.QC
