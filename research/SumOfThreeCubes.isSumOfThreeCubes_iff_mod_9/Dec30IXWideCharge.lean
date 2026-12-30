import Mathlib

/-! The combined Sylvester charge in the variable-width setting. -/
namespace ThreeCubesResearch.IX.WideCharge

variable {x i I c d h W L B a b M N r A g g' ε ε' q q' y F H : ℝ}

/-- N does not exceed the maximum accumulated loss, and the increase
in the opposite late slope can be bounded using the excess r in M. -/
theorem caps (hw : 2 ≤ W)
    (hx : 0 ≤ x) (hx' : x ≤ 3/7)
    (ha : a=(3-x)/2) (hb : b=(3+x)/2) (hB : B=(1+x)*W/2)
    (hM : M=2*B-d+r) (hd : 0 ≤ d)
    (hN : N=M+x+h) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hN' : N ≤ B/2+3*b/2)
    (hA : A=max a (M/W)) :
    N ≤ W*b ∧ b ≤ W ∧ A ≤ b ∧ a ≤ A ∧ M ≤ A*W ∧
    (A-a)*W ≤ 3*x*W/2+r := by
  have hp : 0 < W := by linarith only [hw]
  have hcap : N ≤ W*b := by
    rw [hb] at hN' ⊢
    linarith only [hN',hB,hx',hw,mul_nonneg hx (sub_nonneg.mpr hw)]
  have hmx := mul_nonneg hx hp.le
  have hb' : M/W ≤ b := (div_le_iff₀ hp).mpr (by linarith only [hcap,hN,hx,hh])
  have ha' : a ≤ b := by linarith only [hx,ha,hb]
  rw [hA]
  refine ⟨hcap,by linarith only [hw,hb,hx'],max_le ha' hb',le_max_left _ _,
    (div_le_iff₀ hp).mp (le_max_right _ _),?_⟩
  rcases le_total a (M/W) with h0|h0
  · rw [max_eq_right h0,sub_mul,div_mul_cancel₀ _ hp.ne']
    rw [ha]
    linarith only [hM,hB,hd,hp]
  rw [max_eq_left h0]
  linarith only [hr,hmx]

theorem heights (hw : 2 ≤ W) (hx : 0 ≤ x) (hh : 0 ≤ h)
    (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hM : M=(1+x)*W-d+r) (hN : N=M+x+h)
    (hb : b ≤ W) (hA : A ≤ W)
    (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (h0 : q ≤ ε) (h1 : q' ≤ ε')
    (ha : q ≤ a) (hb' : q' ≤ b)
    (hH : H=b*(ε-q+W*q')+A*(ε'-q'+W*q)-(W*b-N)*q'-(W*A-M)*q) :
    H ≤ W*(ε+ε')+a*(x*W+r)+b*(x*W+r+x+h) := by
  have hp : 0 ≤ x*W+r := add_nonneg (mul_nonneg hx (by linarith only [hw])) hr
  have hp' : 0 ≤ x*W+r+x+h := by linarith only [hp,hx,hh]
  rw [hN,hM] at hH
  linarith only [hH,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h0),
    mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_right ha hp,mul_le_mul_of_nonneg_right hb' hp',
    mul_nonneg hd hq,mul_nonneg hd hq']

/-- Cancellation of the two height terms leaves enough room to pay the
positive part of the difference in degrees and both slope losses. -/
theorem charge
    (hw : 2 ≤ W)
    (hx : 0 ≤ x) (hx' : x ≤ 3/7) (hi : 0 ≤ i) (hi' : i ≤ 1/2)
    (hh : i ≤ h) (hd : 0 ≤ d) (hd' : d ≤ 3/2)
    (hc : 2*I ≤ c) (hr : 0 ≤ r)
    (ha : a=(3-x)/2) (hb : b=(3+x)/2)
    (hL : L=(1-x)*W/2) (hB : B=(1+x)*W/2) (hI : I=i*W)
    (hM : M=2*B-d+r) (hN : N=M+x+h)
    (hy : 0 ≤ y) (hy' : y*W ≤ 3*x*W/2+r)
    (hH : H ≤ W*(ε+ε')+a*(x*W+r)+b*(x*W+r+x+h))
    (hF : F=a*(2*B-2*d+b)+b*(2*L-2*c+a-h)-b*N-a*M
          -(N-L+2*I)-(1-2*i)*(B-d)+b*(B+I)+(a+y)*(L-2*I)+M*i) :
    F+H ≤ W*(ε+ε')+9/2+W/2+2*d-2*x-14*i := by
  have hp : 0 ≤ W := by linarith only [hw]
  have hmx := mul_nonneg hx hp
  have hb' : 3/2 ≤ b := by linarith only [hx,hb]
  have hi2 : 2*i ≤ I := by
    linarith only [hI,mul_le_mul_of_nonneg_left hw hi]
  have hI0 : 0 ≤ I := by linarith only [hi2,hi]
  have he : F+a*(x*W+r)+b*(x*W+r+x+h)
        = 9/2+W/2-x^2*(W+1)/2-2*x*W-x-(1+b)*h+(2+x)*d-r-2*b*c
              +(-3/2+7*x/2)*I-3*d*i+r*i+y*(L-2*I) := by
    rw [hF,hN,hM,hL,hB,hI,ha,hb]
    ring
  have hcost : 6*I ≤ 2*b*c := by
    linarith only [mul_le_mul_of_nonneg_left hc (by linarith only [hb'] : 0 ≤ b),
      mul_le_mul_of_nonneg_right hb' hI0]
  have hcost' : (5/2)*i ≤ (1+b)*h := by
    linarith only [hh,mul_le_mul_of_nonneg_right hb' (hi.trans hh)]
  have hs : y*(L-2*I) ≤ 3*x*W/4+r/2 := by
    have h : L-2*I ≤ W/2 := by linarith only [hL,hmx,hI0]
    linarith only [hy',mul_le_mul_of_nonneg_left h hy]
  have hxi : (-3/2+7*x/2)*I ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith only [hx']) hI0
  have hrx : x*d-5*x*W/4-x ≤ -2*x := by
    linarith only [mul_le_mul_of_nonneg_left hd' hx,mul_le_mul_of_nonneg_left hw hx]
  linarith only [he,hH,hcost,hcost',hs,hxi,hrx,hi,hi2,mul_nonneg hd hi,
    mul_le_mul_of_nonneg_left hi' hr,
    mul_nonneg (sq_nonneg x) (add_nonneg hp zero_le_one)]

#print axioms caps
#print axioms heights
#print axioms charge

end ThreeCubesResearch.IX.WideCharge
