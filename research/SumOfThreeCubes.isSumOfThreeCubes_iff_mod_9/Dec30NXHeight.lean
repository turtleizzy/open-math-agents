import Dec30NXCoord

/-! Integer bounds for the isolated coordinate and the height of the pair. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace SplitShift.Bounds
variable {n g K B p T σ a v A J : ℤ}

theorem low_weight (q : Bounds n g K B p T) :
    0 < g^3*T ∧ g^3*T ≤ 2*(K^7*B^20) ∧ g^3*T ≤ 2*(K^4*B^2) := by
  obtain ⟨u,hk,hb,_,ht⟩ := q.positive
  have pg : g ≤ K := by have := q.big; omega
  have pk : 0 < K := by omega
  have h : g^3*T ≤ 2*(K^4*B^2) := by
    rw [show 2*(K^4*B^2) = K^3*(2*K*B^2) by ring]
    exact mul_le_mul (pow_le_pow_left₀ u.le pg _) q.tU ht.le (by positivity)
  exact ⟨by positivity, h.trans <| mul_le_mul_of_nonneg_left
    (q.mono (by decide : 4≤7) (by decide : 2≤20)) (by decide),h⟩

theorem bound_x (q : Bounds n g K B p T) (hs : σ^2=1)
    (h : SplitShift n g B (σ*p) (-T) a v A J) :
    K^7*B^20 ≤ 24*(g^3*(-x (-T) a v)) ∧ g^3*(-x (-T) a v) ≤ 110*(K^7*B^20) := by
  obtain ⟨pl,pu⟩ := q.powers hs h 2
  norm_num at pl pu
  obtain ⟨u,l,_⟩ := q.low_weight
  unfold x
  constructor <;> linarith only [pl,pu,u,l]

theorem bound_A (q : Bounds n g K B p T) (hs : σ^2=1)
    (h : SplitShift n g B (σ*p) (-T) a v A J) :
    K^9*B^26 ≤ 72*(g^4*(-A)) ∧ g^4*(-A) ≤ 444*(K^9*B^26) := by
  obtain ⟨pl,pu⟩ := q.powers hs h 3
  norm_num at pl pu
  obtain ⟨u,_,l⟩ := q.low_weight
  obtain ⟨la,ua,_⟩ := q.shift hs h
  obtain ⟨_,hk,hb,_⟩ := q.positive
  have pk : 0 < K := by omega
  have pa : 0 < g*(-a) := by linarith only [la,show 0 < K^2*B^7 by positivity]
  have low := mul_pos pa u
  have high := mul_le_mul ua l u.le (by positivity)
  have le := q.mono (by decide : 6≤9) (by decide : 9≤27)
  have e := congrArg (fun w => -g^4*w) h.difference
  constructor
  all_goals apply le_of_mul_le_mul_left _ hb
  all_goals linarith only [e,pl,pu,low,high,le]

#print axioms bound_x
#print axioms bound_A
end SplitShift.Bounds

end ThreeCubesResearch.NX
