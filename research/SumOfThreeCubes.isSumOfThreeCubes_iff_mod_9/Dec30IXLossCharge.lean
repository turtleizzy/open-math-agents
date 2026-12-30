import Mathlib

/-! Two internal gains and the retained charge on the residual multiplicities. -/
namespace ThreeCubesResearch.IX.LossCharge

variable {x i I c d h W L B a b M N r A g g' ε ε' q q' y F H : ℝ}

theorem heights (hw : 2 ≤ W) (hx : 0 ≤ x) (hh : 0 ≤ h)
    (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hM : M=(1+x)*W-d+r) (hN : N=M+x+h)
    (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (ha : q ≤ a) (hb' : q' ≤ b)
    (hH : H=b*(ε-q+W*q')+A*(ε'-q'+W*q)-(W*b-N)*q'-(W*A-M)*q) :
    H+(W-b)*(ε-q)+(W-A)*(ε'-q') ≤ W*(ε+ε')+a*(x*W+r)+b*(x*W+r+x+h) := by
  have hp : 0 ≤ x*W+r := add_nonneg (mul_nonneg hx (by linarith only [hw])) hr
  have hp' : 0 ≤ x*W+r+x+h := by linarith only [hp,hx,hh]
  rw [hN,hM] at hH
  linarith only [hH,mul_le_mul_of_nonneg_right ha hp,mul_le_mul_of_nonneg_right hb' hp',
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
    (hH : H+(W-b)*(ε-q)+(W-A)*(ε'-q') ≤ W*(ε+ε')+a*(x*W+r)+b*(x*W+r+x+h))
    (hF : F=a*(2*B-2*d+b)+b*(2*L-2*c+a-h)-b*N-a*M
          -(N-L+2*I)-(1-2*i)*(B-d)+b*(B+I)+(a+y)*(L-2*I)+M*i) :
    F+H+(W-b)*(ε-q)+(W-A)*(ε'-q') ≤ W*(ε+ε')+9/2+W/2+2*d-2*x-29*i/2 := by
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


theorem combine {S T s t u v U V P X Y σ τ k k' : ℝ}
    (ha : a=(3-x)/2) (hb : b=(3+x)/2)
    (hU : U=b+v-i) (hV : V=a-h+u)
    (hε : ε=k+3-W-S) (hε' : ε'=k'+3-W-T)
    (hP : P=(W-b)*(S-s)+(W-a)*(T-t)+(W-b)*(ε-q)+(W-A)*(ε'-q')+
         σ*(X-U)+τ*(Y-V))
    (hc : F+H+(W-b)*(ε-q)+(W-A)*(ε'-q') ≤ W*(ε+ε')+9/2+W/2+2*d-2*x-29*i/2)
    (hr : W*(k+k') ≤ F+H+b*(S+x)+a*(T-x-h)-s*U-t*V-σ*(X-U)-τ*(Y-V)+x*i/2) :
    W*(s+t+2*W-6)+s*v+t*u+P ≤
      9/2+W/2+2*d-2*x+x^2-29*i/2+s*i+(t-a)*h+x*i/2 := by
  rw [hU,hV,hε,hε',ha,hb] at hP
  rw [hU,hV,ha,hb] at hr
  rw [hε,hε',hb] at hc
  rw [ha]
  linarith only [hc,hr,hP]

theorem price {s t u v p p₀ j z f P : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 3/7) (ha : 9/7 ≤ a)
    (hi : 0 ≤ i) (hh : 0 ≤ h) (hh' : h ≤ 2*i)
    (hW : W=2+z) (hW' : W ≤ 3)
    (hs : s=(3-i)/2+j) (ht : t=(3-i)/2-j)
    (hs' : s ≤ 9/4) (ht' : t ≤ 9/4)
    (hu : u=p₀-j) (hv : v=p₀+j) (hp : p=p₀+i/2) (hp' : p₀ ≤ 3/2)
    (hf : f=53*z/10-179/50+3*p-2*d)
    (hc : W*(s+t+2*W-6)+s*v+t*u+P ≤
      9/2+W/2+2*d-2*x+x^2-29*i/2+s*i+(t-a)*h+x*i/2) :
    f+P+3*x/2+5*i ≤ 0 := by
  have hcost : s*i+(t-a)*h ≤ 27*i/10 := by
    rcases le_total t a with h1|h1
    · linarith only [hi,mul_le_mul_of_nonneg_right hs' hi,
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) hh]
    have h2 : s+2*(t-a) ≤ 27/10 := by linarith only [hs,ht,ht',ha,hi]
    linarith only [mul_le_mul_of_nonneg_right h2 hi,
      mul_le_mul_of_nonneg_left hh' (sub_nonneg.mpr h1)]
  have he : W*(s+t+2*W-6)+s*v+t*u =
      (2+z)*(3+2*z-2)+3*p-3*i/2-i*p₀-W*i+2*j^2 := by
    rw [hW,hs,ht,hu,hv,hp]
    ring
  linarith only [he,hc,hcost,hW,hf,hi,hx,sq_nonneg (z-1/5),sq_nonneg j,
    mul_le_mul_of_nonneg_left hp' hi,mul_le_mul_of_nonneg_right hW' hi,
    mul_le_mul_of_nonneg_right hx' hx,mul_le_mul_of_nonneg_right hx' hi]

#print axioms heights
#print axioms charge
#print axioms combine
#print axioms price

end ThreeCubesResearch.IX.LossCharge
