import Dec30NXBounds

/-! The displacement has prescribed sign and exact growth order. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace SplitShift.Bounds
variable {n g K B p T σ a v A J : ℤ}

def left (n B p T σ : ℤ) : ℤ := p*T+σ*n*B^3
def right (n B p T σ : ℤ) : ℤ := 2*B^3*T^3+n*B^3-σ*p*T

theorem factors (q : Bounds n g K B p T) (hs : σ^2=1) :
    K^2*B^3 ≤ 2*left n B p T σ ∧ left n B p T σ ≤ 5*(K^2*B^3) ∧
    K^3*B^9 ≤ right n B p T σ ∧ right n B p T σ ≤ 17*(K^3*B^9) := by
  have e := q.level_bound (a:=2) (b:=3) (by decide)
  have b3 : 0 ≤ B^3 := pow_nonneg q.positive.2.2.1.le _
  have hi := mul_le_mul_of_nonneg_right (le_abs_self n) b3
  have lo := mul_le_mul_of_nonneg_right (neg_le_abs n) b3
  obtain ⟨ul,uu⟩ := q.prod
  have cl := mul_le_mul_of_nonneg_right q.cube.1 b3
  have cu := mul_le_mul_of_nonneg_right q.cube.2 b3
  have eq := q.grow (a:=2) (b:=3) (c:=3) (d:=9) (by decide) (by decide)
  have ps := mul_nonneg (abs_nonneg n) b3
  unfold left right
  rcases sign_cases hs with rfl | rfl <;> refine ⟨?_,?_,?_,?_⟩
  all_goals linarith only [e,hi,lo,ul,uu,cl,cu,eq,ps]

theorem bound_J (q : Bounds n g K B p T) (hs : σ^2=1)
    (h : SplitShift n g B (σ*p) (-T) a v A J) :
    K^5*B^10 ≤ 4*(g^2*(σ*J)) ∧ g^2*(σ*J) ≤ 86*(K^5*B^10) := by
  have e : g^2*B^2*(σ*J) = left n B p T σ * right n B p T σ - 4*σ*g^3 := by
    unfold left right
    rcases sign_cases hs with rfl|rfl
    · linear_combination h.formula
    · linear_combination -h.formula
  obtain ⟨u,hk,hb,_⟩ := q.positive
  have pk : 0 < K := by omega
  have small : 16*g^3 ≤ K^5*B^12 := by
    have g1 : (12*g)^3 ≤ K^3 := pow_le_pow_left₀ (by positivity) q.big _
    have g2 := q.grow (a:=3) (b:=0) (c:=5) (d:=12) (by decide) (by decide)
    linarith only [g1,g2,pow_pos u 3]
  obtain ⟨fl,fu,gl,gu⟩ := q.factors hs
  have fg : 0 < left n B p T σ := by linarith only [fl,show 0<K^2*B^3 by positivity]
  have gg : 0 < right n B p T σ := lt_of_lt_of_le (by positivity) gl
  have lower := mul_le_mul fl gl (by positivity) (by positivity)
  have upper := mul_le_mul fu gu gg.le (by positivity)
  constructor
  all_goals apply le_of_mul_le_mul_left _ (show 0 < B^2 by positivity)
  all_goals rcases sign_cases hs with rfl|rfl
  all_goals linarith only [e,small,lower,upper,pow_pos u 3]

#print axioms factors
#print axioms bound_J
end SplitShift.Bounds

end ThreeCubesResearch.NX
