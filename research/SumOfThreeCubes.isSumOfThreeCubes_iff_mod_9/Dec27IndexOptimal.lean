import Dec27IndexSharp

/-! The optimum degrees for this class of polynomial identities. -/
namespace ThreeCubesResearch.CubicIndex
open Polynomial

variable {n : ℚ} {U Z R P : ℚ[X]}

theorem optimal (hn : ¬Repeated n)
    (he : 4*(C n-Z^3)-U^3=3*U*R^2*P)
    (hu : 0 < U.natDegree) (hr : 0 < R.natDegree) (hp : 0 < P.natDegree) :
    3 ≤ U.natDegree ∧ 3 ≤ R.natDegree ∧ 3 ≤ P.natDegree ∧
    4 ≤ max U.natDegree Z.natDegree := by
  obtain ⟨ha,hb,hc⟩ := row_degrees hn he
  refine ⟨by omega,by omega,by omega,?_⟩
  have hu0 : U≠0 := by intro e; simp [e] at hu
  have hr0 : R≠0 := by intro e; simp [e] at hr
  have hp0 : P≠0 := by intro e; simp [e] at hp
  have hl : (4*(C n-Z^3)-U^3).natDegree ≤ 3*max U.natDegree Z.natDegree := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      have hh := natDegree_sub_le (C n) (Z^3)
      rw [natDegree_C,natDegree_pow] at hh
      have h4 : (4:ℚ[X]).natDegree=0 := by compute_degree!
      omega
    · rw [natDegree_pow]; omega
  have h3 : (3:ℚ[X])*U ≠ 0 := mul_ne_zero (by norm_num) hu0
  have h5 := mul_ne_zero h3 (pow_ne_zero 2 hr0)
  rw [he,natDegree_mul h5 hp0,natDegree_mul h3 (pow_ne_zero 2 hr0),
    natDegree_mul (by norm_num) hu0,natDegree_pow] at hl
  omega

#print axioms optimal

end ThreeCubesResearch.CubicIndex
