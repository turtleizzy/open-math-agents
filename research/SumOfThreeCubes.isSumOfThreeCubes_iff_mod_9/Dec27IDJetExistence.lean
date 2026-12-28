import Dec27IDJetSecond

/-! A rational polynomial pair whose cube divisor degree ratio exceeds 12/25.
    As usual the variable u represents t³/n. -/

open Polynomial

namespace ThreeCubesResearch.IDJetSecond

set_option maxHeartbeats 1000000 in
theorem degJ : J.natDegree = 4 := by
  unfold J A
  compute_degree!

set_option maxHeartbeats 2000000 in
theorem degG : G.natDegree = 11 := by
  unfold G E F P J A
  compute_degree!

theorem degT : T.natDegree = 34 := by
  have h : G≠0 := by intro h; have he:=degG; simp [h] at he
  unfold T
  rw [natDegree_mul X_ne_zero (pow_ne_zero _ h),natDegree_X,natDegree_pow,degG]

theorem degD : D.natDegree = 38 := by
  have h : (1-T).natDegree=34 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_one,degT];decide),degT]
  have he : 1-T≠0 := by intro he; simp [he] at h
  have hj : J≠0 := by intro h'; have he':=degJ; simp [h'] at he'
  unfold D
  rw [natDegree_mul he hj,h,degJ]

theorem degV : V.natDegree = 79 := by
  have h : G≠0 := by intro h; have he:=degG; simp [h] at he
  have ht : T≠0 := by intro h'; have he:=degT; simp [h'] at he
  have hp : (P T).natDegree=68 := by
    let p : R := 2*X^2 - 7*X + 14
    have hp : p.natDegree=2 := by dsimp [p]; compute_degree!
    have he : P T = p.comp T := by simp [P,p,sub_comp,add_comp,mul_comp,pow_comp]
    rw [he,natDegree_comp,hp,degT]
  have hp' : P T≠0 := by intro h'; simp [h'] at hp
  unfold V
  rw [natDegree_mul (mul_ne_zero h hp') (show C (1/9:ℚ) ≠ 0 by simp),
      natDegree_mul h hp', degG,hp,natDegree_C]

theorem existence :
    ∃ V' D' : ℚ[X], V' ≠ 0 ∧ D'^3 ∣ 1-X*V'^3 ∧
      1143*(3*V'.natDegree+1) ≤ 2380*(3*D'.natDegree) :=
  IDJetGrow.improve_second degV degD product

#print axioms existence
end ThreeCubesResearch.IDJetSecond
