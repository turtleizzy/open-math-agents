import Mathlib

/-! Bounds for the primitive projective pair. -/
namespace ThreeCubesResearch.IX.Width

open Polynomial

variable {K : Type*} [Field K]

/-- For proportional pairs, one top degree of the primitive pair is
bounded by the corresponding projected component. -/
theorem one_degree {P Q A B : K[X]} {j : ℕ}
    (hp : IsCoprime P Q) (h : P*B=Q*A)
    (hab : A ≠ 0 ∨ B ≠ 0) (ha : A.natDegree ≤ j) : P.natDegree ≤ j := by
  by_cases hA : A=0
  · have hB := hab.resolve_left (not_not.mpr hA)
    rw [hA, mul_zero] at h
    have hP := (mul_eq_zero.mp h).resolve_right hB
    simp [hP]
  · exact (natDegree_le_of_dvd
      (hp.dvd_of_dvd_mul_left (show P ∣ Q*A by rw [← h]; exact dvd_mul_right _ _)) hA).trans ha

/-- Dividing out the common powers of X and X+C r leaves a pair
of width at most the projected coordinate bound. -/
theorem primitive_bound {P Q A B : K[X]} {j z h : ℕ} {r : K}
    (hp : IsCoprime P Q) (hdir : P*B=Q*A)
    (hab : A ≠ 0 ∨ B ≠ 0) (ha : A.natDegree ≤ j) (hb : B.natDegree ≤ j) :
    let U := X^z * (X + C r)^h
    max (U*P).natDegree (U*Q).natDegree ≤ z+h+j := by
  have hP := one_degree hp hdir hab ha
  have hQ := one_degree hp.symm hdir.symm hab.symm hb
  have hU : (X^z * (X + C r)^h).natDegree ≤ z+h :=
    natDegree_mul_le.trans (by simp [natDegree_pow])
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add hU hP))
    (natDegree_mul_le.trans (Nat.add_le_add hU hQ))

/-- A determinant with both entries of one pair divisible by X cannot
be a nonzero constant. -/
theorem constant_test {P Q A B : K[X]} {a : K} (hp : X ∣ P) (hq : X ∣ Q)
    (h : P*B-Q*A=C a) : P*B=Q*A := by
  have hd := dvd_sub (dvd_mul_of_dvd_left hp B) (dvd_mul_of_dvd_left hq A)
  rw [h, X_dvd_iff] at hd
  have ha : a=0 := by simpa using hd
  rw [ha, map_zero] at h
  exact sub_eq_zero.mp h

#print axioms one_degree
#print axioms primitive_bound
#print axioms constant_test

end ThreeCubesResearch.IX.Width
