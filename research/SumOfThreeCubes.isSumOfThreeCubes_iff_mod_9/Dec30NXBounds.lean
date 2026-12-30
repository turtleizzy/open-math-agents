import Dec30NXAmple

/-! Integer bounds on the two auxiliary parameters. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace SplitShift

structure Bounds (n g K B p T : ℤ) : Prop where
  level : |n| < g
  big : 12*g ≤ K
  denominator : 1 ≤ B
  pL : K*B ≤ p
  pU : p ≤ 2*K*B
  tL : K*B^2 ≤ T
  tU : T ≤ 2*K*B^2

namespace Bounds
variable {n g K B p T σ : ℤ}

theorem positive (q : Bounds n g K B p T) :
    0 < g ∧ 12 ≤ K ∧ 0 < B ∧ 0 < p ∧ 0 < T := by
  have g0 := lt_of_le_of_lt (abs_nonneg n) q.level
  have k0 := q.big
  have b0 := q.denominator
  have pk : 0 < K := by omega
  have pb : 0 < B := by omega
  exact ⟨g0,by omega,pb,lt_of_lt_of_le (by positivity) q.pL,
    lt_of_lt_of_le (by positivity) q.tL⟩

theorem mono (q : Bounds n g K B p T) {a b c d : ℕ} (u : a ≤ c) (v : b ≤ d) :
    K^a*B^b ≤ K^c*B^d := by
  have hk : 1 ≤ K := by have := q.positive.2.1;omega
  have hb := q.denominator
  gcongr

theorem grow (q : Bounds n g K B p T) {a b c d : ℕ} (u : a < c) (v : b ≤ d) :
    12*(K^a*B^b) ≤ K^c*B^d := by
  obtain ⟨_,hk,hb,_⟩ := q.positive
  have kk : 0 < K := by omega
  apply le_trans _ (q.mono u v)
  rw [pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ K^a*B^b)]

theorem prod (q : Bounds n g K B p T) :
    K^2*B^3 ≤ p*T ∧ p*T ≤ 4*(K^2*B^3) := by
  obtain ⟨_,hk,hb,hp,hT⟩ := q.positive
  have kk : 0 < K := by omega
  constructor
  · rw [show K^2*B^3 = K*B*(K*B^2) by ring]
    exact mul_le_mul q.pL q.tL (by positivity) hp.le
  rw [show 4*(K^2*B^3) = (2*K*B)*(2*K*B^2) by ring]
  exact mul_le_mul q.pU q.tU hT.le (by positivity)

theorem cube (q : Bounds n g K B p T) :
    K^3*B^6 ≤ T^3 ∧ T^3 ≤ 8*(K^3*B^6) := by
  have k : 0 < K := by have := q.positive.2.1; omega
  have b := q.positive.2.2.1
  constructor
  · rw [show K^3*B^6 = (K*B^2)^3 by ring]
    exact pow_le_pow_left₀ (by positivity) q.tL _
  rw [show 8*(K^3*B^6) = (2*K*B^2)^3 by ring]
  exact pow_le_pow_left₀ q.positive.2.2.2.2.le q.tU _

theorem level_bound (q : Bounds n g K B p T) {a b : ℕ} (ha : 1 ≤ a) :
    12*(|n| * B^b) ≤ K^a*B^b := by
  rw [← mul_assoc]
  apply le_trans _ (q.mono ha le_rfl)
  rw [pow_one]
  have h := q.big
  have h' := q.level
  have hb := q.positive.2.2.1
  exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

theorem sign_cases (h : σ^2 = 1) : σ = 1 ∨ σ = -1 := by
  have e : (σ-1)*(σ+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp e with e|e <;> omega

#print axioms grow
#print axioms prod
#print axioms cube
#print axioms level_bound
end Bounds
end SplitShift

end ThreeCubesResearch.NX
