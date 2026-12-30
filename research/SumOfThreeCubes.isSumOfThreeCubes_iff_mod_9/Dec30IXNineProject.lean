import Mathlib

/-! Degree-one projection and the separation at an intervening law. -/
namespace ThreeCubesResearch.IX.Nine

open Polynomial
variable {K : Type*} [Field K] {A B C D P R U V : K[X]}

/-- The first component has the larger vanishing order at X=0.
Inputs A and B have already had the common X-power removed. -/
theorem first_vanishes (h : A*D = B*C)
    (hA : A.eval 0 = 0) (hB : B.eval 0 ≠ 0) :
    C.eval 0 = 0 := by
  have hh := congrArg (Polynomial.eval 0) h
  rw [eval_mul,eval_mul,hA,zero_mul] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left hB

/-- The second component has strictly higher degree, while the
projecting pair has degree at most one in X. -/
theorem first_constant (h : A*D = B*C)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0 ∨ D ≠ 0)
    (hdeg : A.natDegree < B.natDegree) (hsmall : D.natDegree ≤ 1) :
    C.natDegree = 0 ∧ C.eval 0 ≠ 0 := by
  have hc : C ≠ 0 := by
    intro hc
    rw [hc,mul_zero] at h
    exact (hC.resolve_left (not_not.mpr hc)) ((mul_eq_zero.mp h).resolve_left hA)
  have hd : D ≠ 0 := by
    intro hd
    rw [hd,mul_zero] at h
    exact mul_ne_zero hB hc h.symm
  have h1 := congrArg natDegree h
  rw [natDegree_mul hA hd,natDegree_mul hB hc] at h1
  have hz : C.natDegree = 0 := by omega
  refine ⟨hz,?_⟩
  have hx := eq_C_of_natDegree_eq_zero hz
  intro h0
  rw [hx, eval_C] at h0
  apply hc
  rw [hx,h0,map_zero]

theorem separation {i j : ℕ} (h : P*V = R*U)
    (hP : P ≠ 0) (hV : V ≠ 0) (hi : X^i ∣ P)
    (hj : R.natDegree ≤ j) :
    i ≤ j+U.natDegree := by
  have h1 := natDegree_le_of_dvd hi hP
  rw [natDegree_X_pow] at h1
  have h2 := congrArg natDegree h
  rw [natDegree_mul hP hV] at h2
  have h3 : (R*U).natDegree ≤ j+U.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add hj le_rfl)
  omega

#print axioms first_vanishes
#print axioms first_constant
#print axioms separation

end ThreeCubesResearch.IX.Nine
