import Mathlib

/-! Polynomial comparisons in a leading residue field. -/
namespace ThreeCubesResearch.IX.Switch

open Polynomial

variable {K : Type*} [Field K] {A B C D : K[X]}

/-- Dehomogenize with the other variable equal to one. If the top
degree is too small to accommodate the forced factor, the two pairs
are projectively equal. -/
theorem parallel {a b e : ℕ}
    (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ a)
    (hC : C.natDegree ≤ b) (hD : D.natDegree ≤ b)
    (hpow : X^e ∣ A*D-B*C) (h : a+b < e) :
    A*D = B*C := by
  by_contra hne
  have h0 : A*D-B*C ≠ 0 := sub_ne_zero.mpr hne
  have h1 := Polynomial.natDegree_le_of_dvd hpow h0
  rw [natDegree_X_pow] at h1
  have h2 : (A*D-B*C).natDegree ≤ a+b := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (Nat.add_le_add hA hD)
    · exact natDegree_mul_le.trans (Nat.add_le_add hB hC)
  omega

/-- Transfer of a fixed nonvertical direction. -/
theorem direction {c : K} (h : A*D = B*C) (hC : C ≠ 0)
    (hD : D = C * Polynomial.C c) :
    B = A * Polynomial.C c := by
  apply mul_right_cancel₀ hC
  rw [← h, hD]
  ring

/-- Transfer of the vertical direction. -/
theorem vertical (h : A*D = B*C) (hC : C = 0) (hD : D ≠ 0) :
    A = 0 := by
  rw [hC,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_right hD

#print axioms parallel
#print axioms direction
#print axioms vertical

end ThreeCubesResearch.IX.Switch
