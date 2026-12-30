import Dec30IXResRange

/-! The final contradiction for the limiting orders and degree budgets. -/
namespace ThreeCubesResearch.IX.Res

variable {x i d c h r y a b M N : ℝ}

/-- The constant part of the two weighted resultant budgets. -/
theorem fixed_cost
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hi : 0 ≤ i) (hi' : i ≤ 1/17)
    (hc : 4*i ≤ c) (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hh : 0 ≤ h) (hr : 0 ≤ r) (hy : 0 ≤ y) (hy' : y ≤ (3*x+r)/2)
    (ha : a = (3-x)/2) (hb : b = (3+x)/2)
    (hM : M = 2+2*x-d+r) (hN : N=M+x+h) :
    a*(2*(1+x-d)+b)+b*(2*(1-x-c)+a-h)
      - b*N - a*M - (N-(1-x-4*i)) - (1-2*i)*(1+x-d)
      + b*(1+x+2*i) + (a+y)*(1-x-4*i) + M*i ≤
    11/2+2*d-21*x/2-11*i-4*h-17*r/5 := by
  rw [ha,hb,hN,hM]
  have hc' : 0 ≤ c := by linarith only [hc, hi]
  linarith only [hy',hc,hi,hr,mul_nonneg hi hd, mul_nonneg hx hc',
    mul_le_mul_of_nonneg_right hd' hx, mul_nonneg hh hx, mul_nonneg hx hy,
    mul_le_mul_of_nonneg_left hx' hi, mul_le_mul_of_nonneg_right hi' hr,
    mul_nonneg hi hy, sq_nonneg x]

/-- The surplus at specified rational roots offsets the cost of their
multiplicity in the opposite frame. -/
theorem factor_cost {ε η q q' : ℝ}
    (hx : 0 ≤ x) (hd : 0 ≤ d) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hb : b ≤ 2) (ha : a+y ≤ 2)
    (hM : M = 2+2*x-d+r) (hN : N=M+x+h)
    (hq : 0 ≤ q) (hq' : 0 ≤ q') (he : q ≤ ε) (hf : q' ≤ η)
    (he' : ε ≤ 11/10) (hf' : η ≤ 11/10) :
    b*(ε-q+2*q') + (a+y)*(η-q'+2*q) - (2*b-N)*q' - (2*(a+y)-M)*q ≤
      2*(ε+η) + 11*x/2 + 11*r/5 + 11*h/10 := by
  have h1 := mul_le_mul_of_nonneg_left (he.trans he') (show 0 ≤ 2*x+r by linarith only [hx,hr])
  have h2 := mul_le_mul_of_nonneg_left (hf.trans hf') (show 0 ≤ 3*x+r+h by linarith only [hx,hr,hh])
  rw [hN,hM]
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hf),
    mul_nonneg hd hq,mul_nonneg hd hq']

set_option maxHeartbeats 500000 in
/-- The two degree estimates cannot both hold. This is a statement
about normalized real inputs, conditional on the resultant bounds. -/
theorem impossible {S T k k' ε η q q' A B : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 3/7) (hi : 0 ≤ i) (hi' : i ≤ 1/17)
    (hc : 4*i ≤ c) (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hh : 0 ≤ h) (hr : 0 ≤ r)
    (ha : a = (3-x)/2) (hb : b = (3+x)/2)
    (hM : M = 2+2*x-d+r) (hN : N = M+x+h) (hM' : N ≤ 2*b)
    (hy : y = max 0 ((M-2*a)/2))
    (hS : 143/56+13*d/28 ≤ S) (hT : 143/56+13*d/28 ≤ T)
    (hst : 39/7-13*i/7 ≤ S+T)
    (hA : A = max 0 (3+x-S)) (hB : B = max 0 (3-x-T))
    (heq : ε = k+1-S) (heq' : η = k'+1-T)
    (hq : 0 ≤ q) (hq' : 0 ≤ q') (he : q ≤ ε) (hf : q' ≤ η)
    (he' : ε ≤ 15/14) (hf' : η ≤ 15/14)
    (hL : 2*k ≤ a*(1+x-d+b) + b*(1-x-c) - b*N - (N-(1-x-4*i)) +
      A/2*(S+x) + b*(1+x+2*i+ε-q+2*q') - (2*b-N)*q')
    (hR : 2*k' ≤ a*(1+x-d) + b*(1-x-c+a-h) - a*M - (1-2*i)*(1+x-d) +
      B/2*(T-x-h) + (a+y)*(1-x-4*i+η-q'+2*q) - (2*(a+y)-M)*q + M*i) :
    False := by
  have hx0 : x ≤ 1/2 := by linarith only [hx']
  have hb0 : b ≤ 2 := by linarith only [hb,hx']
  have hy0 : 0 ≤ y := hy.symm ▸ le_max_left _ _
  have hy1 : y ≤ (3*x+r)/2 := by
    rw [hy]
    exact max_le (by linarith only [hx,hr]) (by linarith only [hM,ha,hd])
  have ha0 : a+y ≤ 2 := by
    rw [hy, ← le_sub_iff_add_le']
    exact max_le (by linarith only [ha,hx])
      (by linarith only [hb0,hM',hN,hx,hh])
  have h1 := fixed_cost hx hx0 hi hi' hc hd hd' hh hr hy0 hy1 ha hb hM hN
  have h2 := factor_cost hx hd hh hr hb0 ha0 hM hN hq hq' he hf
    (by linarith only [he']) (by linarith only [hf'])
  obtain ⟨h3,h4⟩ := first_loss hx hx' hi hi' hd hd' hS hT hst hA hB
  have h5 := first_loss_cost hx hh hA hB h3 h4
  linarith only [hL,hR,h1,h2,h5,heq,heq',hst,hx,hi,hh,hr,hd']

#print axioms fixed_cost
#print axioms factor_cost
#print axioms impossible

end ThreeCubesResearch.IX.Res
