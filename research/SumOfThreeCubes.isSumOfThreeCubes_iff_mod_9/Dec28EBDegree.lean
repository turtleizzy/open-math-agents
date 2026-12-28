import Dec28EBQuadratic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots

namespace ThreeCubesResearch.QuadraticContact

open Polynomial

private theorem leading {S T : ℚ[X]} (s : S≠0) :
    let m := max S.natDegree T.natDegree
    (S^2+C 3*T^2).coeff (m+m)≠0 := by
  let m := max S.natDegree T.natDegree
  have u : S.natDegree ≤ m := le_max_left _ _
  have w : T.natDegree ≤ m := le_max_right _ _
  have c : S.coeff m ≠ 0 ∨ T.coeff m ≠ 0 := by
    by_cases b : T.natDegree ≤ S.natDegree
    · left
      unfold m
      rw [max_eq_left b, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr s
    have ht : T ≠ 0 := by intro z; apply b; simp [z]
    right
    unfold m
    rw [max_eq_right (le_of_not_ge b),coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr ht
  change (S^2+C 3*T^2).coeff (m+m) ≠ 0
  rw [coeff_add,coeff_C_mul,sq,sq,coeff_mul_add_eq_of_natDegree_le u u,
    coeff_mul_add_eq_of_natDegree_le w w]
  rcases c with h|h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (T.coeff m)]
  nlinarith [sq_pos_of_ne_zero h, sq_nonneg (S.coeff m)]

theorem degree_bound {Y Z : ℚ[X]} (s : Y+Z≠0) :
    (Y+Z).natDegree + 2*max (Y+Z).natDegree (Y-Z).natDegree ≤ (Y^3+Z^3).natDegree := by
  have l := leading (T:=Y-Z) s
  have h : (Y+Z)^2+C 3*(Y-Z)^2≠0 := by
    intro e
    apply l
    rw [e,coeff_zero]
  have k : C (4:ℚ)*(Y^3+Z^3)=(Y+Z)*((Y+Z)^2+C 3*(Y-Z)^2) := by
    apply Polynomial.funext
    intro t
    simp
    ring
  rw [← natDegree_C_mul (p:=Y^3+Z^3) (a:=4) (by norm_num : (4:ℚ)≠0),k,natDegree_mul s h,two_mul]
  exact Nat.add_le_add_left (le_natDegree_of_ne_zero l) _

theorem decomposition {Y : ℚ[X]} (d : Y.natDegree ≤ 3) (t : ℚ) :
    Y.eval t = Y.coeff 3*t^3+Y.coeff 2*t^2+Y.coeff 1*t+Y.coeff 0 := by
  have j := congrArg (eval t) (Y.as_sum_range_C_mul_X_pow' (n:=4) (by omega))
  simpa [Finset.sum_range_succ,add_comm,add_left_comm,add_assoc] using j

theorem evaluation_bound {Y Z : ℚ[X]} {L κ α β : ℚ}
    (u : L≠0) (r : ∀ t : ℚ,
      (Y.eval t)^3+(Z.eval t)^3 = L*(1+t+t^2)+κ*t^3*(α*t+β)^3) :
    (Y+Z).natDegree + 2*max (Y+Z).natDegree (Y-Z).natDegree ≤
      3+3*(C α*X+C β).natDegree := by
  have j : Y+Z≠0 := by
    intro h
    have a := congrArg (eval 0) h
    simp at a
    have k := r 0
    apply u
    rw [eq_neg_of_add_eq_zero_left a] at k
    linear_combination -k
  apply (degree_bound j).trans
  have g : Y^3+Z^3=C L*(1+X+X^2)+C κ*X^3*(C α*X+C β)^3 := by
    apply Polynomial.funext
    intro t
    simpa using r t
  rw [g]
  apply natDegree_add_le_of_degree_le
  · apply (natDegree_C_mul_le _ _).trans
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le <;> simp
      omega
    rw [natDegree_pow,natDegree_X]
    omega
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  have k := natDegree_C_mul_le κ ((X:ℚ[X])^3)
  rw [natDegree_pow,natDegree_X] at k
  omega

#print axioms degree_bound
#print axioms evaluation_bound

end ThreeCubesResearch.QuadraticContact
