import Dec26GCMatrix
import Dec26GridQuadratic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! The companion, marked matrix and denominator-cleared conjugator
of Dec29FXUnitary.md. -/

namespace ThreeCubesResearch.FX.Unitary

open Matrix NormGrid

abbrev Mat (R : Type*) := Matrix (Fin 3) (Fin 3) R

variable {R : Type*} [CommRing R]

def J : Mat R := !![1,0,0; 0,0,1; 0,1,0]
def X (n : R) : Mat R := !![0,0,1; 1,0,0; 0,n,0]
def M (w z x b B e : R) : Mat R := !![x,0,B; b,w*x,0; 0,e,z*x]
def P (w z x b B : R) : Mat R := !![B,-B*w*x,0; 0,b*B,0; z*x,w*x^2,1]
def C (n : R) (a : Vec R) : Mat R :=
  !![a.r,n*a.t,a.s; a.s,a.r,a.t; n*a.t,n*a.s,a.r]

set_option maxHeartbeats 550000

variable {w z x n b B e : R}

theorem marked (y z : R) :
    (y+z)*(y^2-y*z+z^2) = y^3+z^3 := by ring

theorem omega_sq (s : w+z+1=0) (p : w*z=1) : w^2=z := by
  linear_combination (w-1)*s - p

theorem omega_cube (s : w+z+1=0) (p : w*z=1) : w^3=1 := by
  rw [pow_succ,omega_sq s p,_root_.mul_comm,p]

theorem det_P (w z x b B : R) : (P w z x b B).det=b*B^2 := by
  simp [P,det_fin_three]
  ring

theorem det_C (n : R) (a : Vec R) : (C n a).det=N n a := by
  simp [C,N,det_fin_three]
  ring

theorem det_M (s : w*z=1) (x b B e : R) :
    (M w z x b B e).det=x^3+e*b*B := by
  simp [M,det_fin_three]
  linear_combination x^3*s

theorem comm_C (n : R) (a : Vec R) : C n a*X n=X n*C n a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [C,X,mul_apply,Fin.sum_univ_three] <;> ring

theorem comp_C (n : R) (a d : Vec R) : C n a*C n d=C n (mul n a d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [C,mul,mul_apply,Fin.sum_univ_three] <;> ring

theorem pair_C (n : R) (a : Vec R) : (C n a)ᵀ*J=J*C n a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J,C,mul_apply,Fin.sum_univ_three]

theorem pair_X (n : R) : (X n)ᵀ*J=J*X n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J,X,mul_apply,Fin.sum_univ_three]

theorem pair_M (w z x b B e : R) :
    (M z w x B b e)ᵀ*J=J*M w z x b B e := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J,M,mul_apply,Fin.sum_univ_three]

theorem pair_P (s : w+z+1=0) (p : w*z=1) (x b B : R) :
    (P z w x B b)ᵀ*J*P w z x b B=(b*B) • J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P,J,mul_apply,Fin.sum_univ_three] <;> try ring1
  linear_combination b*B*x^2*(s+p)

theorem conjugate (s : w+z+1=0) (p : w*z=1) (eq : x^3+e*b*B=n) :
    P w z x b B*X n=M w z x b B e * P w z x b B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P,M,X,mul_apply,Fin.sum_univ_three] <;> try ring1
  · linear_combination -B*x*s
  · linear_combination -x^2*(omega_sq (by rw [add_comm z w]; exact s) (by rw [_root_.mul_comm]; exact p))
  · linear_combination -eq - x^3*p

#print axioms omega_cube
#print axioms det_C
#print axioms det_M
#print axioms pair_C
#print axioms pair_M
#print axioms pair_P
#print axioms conjugate

end ThreeCubesResearch.FX.Unitary
