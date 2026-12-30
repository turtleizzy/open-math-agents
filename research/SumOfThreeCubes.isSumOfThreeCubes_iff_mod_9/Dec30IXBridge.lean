import Mathlib

/-! Arithmetic at two consecutive balanced modulus powers. -/
namespace ThreeCubesResearch.IX.Bridge

set_option maxHeartbeats 800000

variable {B P Q a S T H X Y d A V d' A' V' G K : ℤ}

/-- The two marker statements at the ends of a gap. The first
coordinate in the second frame is multiplied by P. -/
structure Pair (B P Q a S T d A V d' A' V' : ℤ) : Prop where
  umark : B ∣ A - d*S
  vmark : B ∣ V - d*T
  uplus : B*P*Q ∣ A' - d'*P*S
  vplus : B*P*Q ∣ V' - d'*(a*S+Q*T)

/-- A lift at the middle modulus fixes the ratio at both ends. -/
theorem agree (h : Pair B P Q a S T d A V d' A' V')
    (hg : G ≠ 0) (hm : B*Q ∣ K-G*S)
    (hl : |A*G-d*K| < B) (hr : |A'*G-d'*P*K| < B*P*Q) :
    d*A' = P*d'*A := by
  have el : A*G-d*K=0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=B)
    · rw [show A*G-d*K = (A-d*S)*G-d*(K-G*S) by ring]
      exact dvd_sub (dvd_mul_of_dvd_left h.umark _)
        (dvd_mul_of_dvd_right ((dvd_mul_right B Q).trans hm) _)
    · rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
      exact hl.trans_le (le_abs_self _)
  have er : A'*G-d'*P*K=0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=B*P*Q)
    · rw [show A'*G-d'*P*K = (A'-d'*P*S)*G-d'*(P*(K-G*S)) by ring]
      have hk : B*P*Q ∣ P*(K-G*S) := by
        rw [show B*P*Q=P*(B*Q) by ring]
        exact mul_dvd_mul_left _ hm
      exact dvd_sub (dvd_mul_of_dvd_left h.uplus _) (dvd_mul_of_dvd_right hk _)
    · rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
      exact hr.trans_le (le_abs_self _)
  apply mul_right_cancel₀ hg
  linear_combination d*er - P*d'*el

/-- An explicit new multiplier on the shared direction. This
version needs no primality or coprimality assumptions. -/
theorem combine (h : Pair B P Q a S T d A V d' A' V')
    (he : d*A' = P*d'*A) :
    ∃ g k : ℤ, B ∣ k-g*S ∧
      B*P*Q*g = P*(d*V'-a*d'*A-Q*d'*V) ∧
      B*P*Q*k = P*A*V'-a*A*A'-Q*A'*V := by
  obtain ⟨i,hi⟩ := h.umark
  obtain ⟨j,hj⟩ := h.vmark
  obtain ⟨l,hl⟩ := h.uplus
  obtain ⟨m,hm⟩ := h.vplus
  let R := d'*S+B*Q*l
  let e := P*m-a*l
  have ha : A'=P*R := by unfold R; linear_combination hl
  have hv : V'-a*R-Q*d'*T=B*Q*e := by unfold R e; linear_combination hm
  refine ⟨d*e-d'*j,A*e-R*j,⟨i*e-Q*l*j,?_⟩,?_,?_⟩
  · unfold R
    linear_combination e*hi
  · linear_combination -P*d*hv + P*Q*d'*hj + a*(d*ha-he)
  · linear_combination -P*A*hv + P*Q*R*hj + (a*A+Q*V)*ha +
      Q*T*(he-d*ha)

#print axioms agree
#print axioms combine

end ThreeCubesResearch.IX.Bridge
