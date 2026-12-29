import Dec29FiniteDiffExchange

/-! Bounds keeping every starting coordinate in the centred interval. -/
namespace ThreeCubesResearch.FiniteDiff

variable {c r v P Q t K : ℤ} {d i : ℕ}

def cost (P K : ℤ) (d : ℕ) := 108*P*K*(d+1)

theorem bound (hP : 0 < P) (hK : 0 < K) (hc : |c| ≤ 7)
    (hr : |r| ≤ 3*P^4) (hv : |v| ≤ P^2) (hi : i ≤ d) :
    let a := mid c r v P (K*i)
    let z := last c r v P (K*i)
    2*|a| < P^3*cost P K d ∧ 2*|z| < P^3*cost P K d := by
  let W := P^4*K*(d+1)
  have hw : 0 < W := by unfold W; positivity
  have hh : P^4 ≤ W := by
    apply le_trans (b:=P^4*K)
    · exact le_mul_of_one_le_right (by positivity) hK
    apply le_mul_of_one_le_right (by positivity)
    omega
  have B : |P^2*(v+P^2*(K*i))| ≤ W := by
    rw [mul_add]
    calc
      _ ≤ |P^2*v| + |P^2*(P^2*(K*(i:ℤ)))| := abs_add_le _ _
      _ ≤ P^2*P^2 + P^2*(P^2*(K*(d:ℤ))) := by
        rw [abs_of_nonneg (by positivity : 0 ≤ P^2*(P^2*(K*(i:ℤ)))),abs_mul,
          abs_of_nonneg (sq_nonneg P)]
        gcongr
      _ = P^4+P^4*K*(d:ℤ) := by ring
      _ ≤ P^4*K+P^4*K*(d:ℤ) := by
        exact add_le_add (le_mul_of_one_le_right (by positivity) hK) le_rfl
      _ = W := by unfold W; ring
  have cost_eq : P^3*cost P K d = 108*W := by unfold W cost;ring
  have br : |r| ≤ 3*W := by omega
  have bs : |c|^2 ≤ 7^2 := by gcongr
  have ba : |mid c r v P (K*i)| ≤ 3*W+7^2*W := by
    unfold mid
    rw [mul_assoc (c^2)]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_pow]
    exact add_le_add br (mul_le_mul bs B (by positivity) (by norm_num))
  have bz : |last c r v P (K*i)| ≤ 7*(3*W)+2*W := by
    unfold last
    rw [mul_assoc (2:ℤ)]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
    gcongr
  dsimp only
  rw [cost_eq]
  norm_num at ba bz
  constructor <;> omega

theorem fits (hP : 0 < P) (hK : 0 < K) (hc : |c| ≤ 7)
    (hr : |r| ≤ 3*P^4) (hv : |v| ≤ P^2) (hi : i ≤ d)
    (ht : 2*|t| +cost P K d ≤ Q) :
    let a := mid c r v P (K*i)
    let z := last c r v P (K*i)
    2*|a+P^3*t| < P^3*Q ∧ 2*|a-P^3*t| < P^3*Q ∧ 2*|z| < P^3*Q := by
  let a := mid c r v P (K*i)
  obtain ⟨ba,bz⟩ := bound hP hK hc hr hv hi
  have hb : 2*|P^3*t| + P^3*cost P K d ≤ P^3*Q := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < P^3)]
    nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ P^3)]
  have ha := abs_add_le a (P^3*t)
  have hs := abs_sub a (P^3*t)
  have hz := abs_nonneg (P^3*t)
  dsimp only [a] at ha hs ⊢
  exact ⟨by omega,by omega,by omega⟩

#print axioms fits

end ThreeCubesResearch.FiniteDiff
