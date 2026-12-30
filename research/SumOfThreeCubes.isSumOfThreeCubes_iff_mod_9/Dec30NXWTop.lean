import Mathlib

/-! A cubic correction that matches one more leading coefficient. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace RigidCube
variable {P Q : ℚ[X]} {m : ℕ} {a : ℚ}

noncomputable def top (a : ℚ) (m : ℕ) := C a * X^m

theorem top_facts (ha : a≠0) (m : ℕ) :
    top a m≠0 ∧ (top a m).natDegree=m ∧ (top a m).leadingCoeff=a := by
  unfold top
  exact ⟨mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ X_ne_zero),
    natDegree_C_mul_X_pow _ _ ha,leadingCoeff_C_mul_X_pow _ _⟩

theorem add_small (h : Q.natDegree<P.natDegree) :
    (P+Q).natDegree=P.natDegree ∧ (P+Q).leadingCoeff=P.leadingCoeff := by
  exact ⟨natDegree_add_eq_left_of_natDegree_lt h,
    leadingCoeff_add_of_degree_lt' (degree_lt_degree h)⟩

theorem drop (h : Q.natDegree=P.natDegree)
    (i : Q.leadingCoeff=P.leadingCoeff) (p : 0<P.natDegree) :
    (P-Q).natDegree<P.natDegree := by
  by_cases z : P-Q=0
  · simpa [z] using p
  have e : P≠0 := by intro a;rw [a,natDegree_zero] at p;omega
  have j : Q≠0 := by intro a;rw [a,natDegree_zero] at h;omega
  exact natDegree_lt_natDegree z (degree_sub_lt_left
    (by rw [degree_eq_natDegree e,degree_eq_natDegree j,h]) e i.symm)

theorem correction (hp : P≠0) (hq : Q≠0) (lt : Q.natDegree<P.natDegree) :
    ((P+Q)^3-P^3).natDegree=2*P.natDegree+Q.natDegree ∧
    ((P+Q)^3-P^3).leadingCoeff=3*P.leadingCoeff^2*Q.leadingCoeff := by
  let T := C (3:ℚ)*P^2*Q
  let U := C (3:ℚ)*P*Q^2+Q^3
  have g : (P+Q)^3-P^3=T+U := by unfold T U;rw [map_ofNat];ring
  have h3 : (3:ℚ)≠0 := by norm_num
  have i : T.natDegree=2*P.natDegree+Q.natDegree := by
    unfold T
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr h3) (pow_ne_zero _ hp)) hq,
      natDegree_C_mul h3,natDegree_pow]
  have j : U.natDegree<T.natDegree := by
    unfold U
    refine (natDegree_add_le _ _).trans_lt ?_
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr h3) hp) (pow_ne_zero _ hq),
      natDegree_C_mul h3,natDegree_pow,natDegree_pow,i]
    omega
  rw [g,(add_small j).1,(add_small j).2,i]
  unfold T
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow]
  tauto

#print axioms drop
#print axioms correction
end RigidCube

end ThreeCubesResearch.NX
