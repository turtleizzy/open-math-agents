import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A fixed integral matrix space, an exact linear test on its ambient
orbits, and determinant classes for cyclic bases. -/
namespace ThreeCubesResearch.Dec26GCMatrix

open Matrix

abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

def M (x y z : ℤ) : Mat :=
  !![0,y,x-y+z; -x-y+z,-y+z,-y-z; -z,-x,y-z]

def D (x y z : ℤ) : ℤ := (x+z)*(x^2-x*y+y^2)

set_option maxHeartbeats 800000

theorem cube (x y z : ℤ) : M x y z ^ 3 =
    (x^3+y^3+z^3) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, pow_succ, mul_apply, Fin.sum_univ_three] <;> ring

theorem determinant (x y z : ℤ) : (M x y z).det=x^3+y^3+z^3 := by
  simp [M, det_fin_three]
  ring

theorem pair (x y z r s t : ℤ) : (M x y z * M r s t).trace = 0 := by
  simp [trace_fin_three, M]
  ring

theorem traceless (x y z : ℤ) : (M x y z).trace = 0 := by
  simp [trace_fin_three, M]

theorem orthogonal (U : Mat) (ht : U.trace=0) (hq : (U*U).trace=0)
    (hx : (U*M 1 0 0).trace=0) (hy : (U*M 0 1 0).trace=0)
    (hz : (U*M 0 0 1).trace=0) : U=M (-(U 2 1)) (U 0 1) (-(U 2 0)) := by
  simp [M, trace_fin_three, mul_apply, Fin.sum_univ_three] at ht hq hx hy hz
  have hc : U 0 2=U 0 0+U 0 1+2*U 1 1+U 2 0-U 2 1 := by omega
  have hd : U 1 0=U 0 0+U 0 1+2*U 1 1+U 2 0+U 2 1 := by omega
  have hf : U 1 2= -(U 0 1)+U 2 0 := by omega
  have hi : U 2 2= -(U 0 0)-U 1 1 := by omega
  rw [hc,hd,hf,hi] at hq
  have h : (2*U 0 0+(U 0 1+U 1 1+U 2 0))^2+
      3*(U 0 1+U 1 1+U 2 0)^2=0 := by
    linear_combination 2*hq
  have hs : U 0 1+U 1 1+U 2 0=0 := by
    nlinarith [sq_nonneg (2*U 0 0+(U 0 1+U 1 1+U 2 0))]
  rw [hs] at h
  have ha : U 0 0=0 := by nlinarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M] <;> omega

theorem criterion (n : ℤ) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n) ↔
    (∃ U : Mat, U.det=n ∧ U.trace=0 ∧ (U*U).trace=0 ∧
       (U*M 1 0 0).trace=0 ∧ (U*M 0 1 0).trace=0 ∧ (U*M 0 0 1).trace=0) := by
  constructor
  · rintro ⟨x,y,z,h⟩
    exact ⟨M x y z, (determinant x y z).trans h, traceless _ _ _,
      pair _ _ _ _ _ _, pair _ _ _ _ _ _, pair _ _ _ _ _ _, pair _ _ _ _ _ _⟩
  · rintro ⟨U,hd,ht,hq,hx,hy,hz⟩
    rw [orthogonal U ht hq hx hy hz, determinant] at hd
    exact ⟨_,_,_,hd⟩

def cyclic (U : Mat) : Mat :=
  !![0, U 0 1, (U*U) 0 1; 1, U 1 1, (U*U) 1 1; 0, U 2 1, (U*U) 2 1]

theorem cyclic_det (x y z : ℤ) : (cyclic (M x y z)).det = D x y z := by
  simp [cyclic, M, D, det_fin_three, mul_apply, Fin.sum_univ_three]
  ring

def S : Mat := !![-1,0,0; 0,0,1; 0,1,0]

theorem rotate (x y z : ℤ) : M x y z * M 1 1 1 = M 1 1 1 * M z x y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, mul_apply, Fin.sum_univ_three] <;> ring

theorem reflect (x y z : ℤ) : M x y z * S = S * (M x z y)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, S, mul_apply, Fin.sum_univ_three] <;> ring

theorem seed0 (h r : ℤ) :
    27 ∣ ((-6*h + 6*r)^3+(1)^3+(3*h - 1)^3-(0+9*h)) ∧
    9 ∣ (D (-6*h + 6*r) (1) (3*h - 1)-(-1+3*r)) := by
  unfold D
  constructor
  · exact ⟨-7*h^3 + 24*h^2*r - h^2 - 24*h*r^2 + 8*r^3, by ring⟩
  · exact ⟨-12*h^3 + 48*h^2*r - 6*h^2 - 60*h*r^2 + 14*h*r - h + 24*r^3 - 8*r^2 + r, by ring⟩

theorem seed1 (h r : ℤ) :
    27 ∣ ((3*h + 1)^3+(0)^3+(3*r)^3-(1+9*h)) ∧
    9 ∣ (D (3*h + 1) (0) (3*r)-(1+3*r)) := by
  unfold D
  constructor
  · exact ⟨h^3 + h^2 + r^3, by ring⟩
  · exact ⟨3*h^3 + 3*h^2*r + 3*h^2 + 2*h*r + h, by ring⟩

theorem seed2 (h r : ℤ) :
    27 ∣ ((0)^3+(-3*h + 3*r + 1)^3+(6*h - 3*r + 1)^3-(2+9*h)) ∧
    9 ∣ (D (0) (-3*h + 3*r + 1) (6*h - 3*r + 1)-(1+3*r)) := by
  unfold D
  constructor
  · exact ⟨7*h^3 - 9*h^2*r + 5*h^2 + 3*h*r^2 - 6*h*r + 2*r^2, by ring⟩
  · exact ⟨6*h^3 - 15*h^2*r - 3*h^2 + 12*h*r^2 + 4*h*r - 3*r^3 - r^2, by ring⟩

theorem seed3 (h r : ℤ) :
    27 ∣ ((1)^3+(-3*h + 3*r + 1)^3+(6*h - 3*r + 1)^3-(3+9*h)) ∧
    9 ∣ (D (1) (-3*h + 3*r + 1) (6*h - 3*r + 1)-(2+3*r)) := by
  unfold D
  constructor
  · exact ⟨7*h^3 - 9*h^2*r + 5*h^2 + 3*h*r^2 - 6*h*r + 2*r^2, by ring⟩
  · exact ⟨6*h^3 - 15*h^2*r + 12*h*r^2 - h*r - 3*r^3 + r^2, by ring⟩

end ThreeCubesResearch.Dec26GCMatrix

#print axioms ThreeCubesResearch.Dec26GCMatrix.cube
#print axioms ThreeCubesResearch.Dec26GCMatrix.determinant
#print axioms ThreeCubesResearch.Dec26GCMatrix.pair
#print axioms ThreeCubesResearch.Dec26GCMatrix.traceless
#print axioms ThreeCubesResearch.Dec26GCMatrix.orthogonal
#print axioms ThreeCubesResearch.Dec26GCMatrix.criterion
#print axioms ThreeCubesResearch.Dec26GCMatrix.cyclic_det
#print axioms ThreeCubesResearch.Dec26GCMatrix.rotate
#print axioms ThreeCubesResearch.Dec26GCMatrix.reflect
#print axioms ThreeCubesResearch.Dec26GCMatrix.seed0
#print axioms ThreeCubesResearch.Dec26GCMatrix.seed1
#print axioms ThreeCubesResearch.Dec26GCMatrix.seed2
#print axioms ThreeCubesResearch.Dec26GCMatrix.seed3
