import Mathlib

/-! Unmoved weight and the remaining rational multiplicities. -/
namespace ThreeCubesResearch.IX.LossGain

variable {s t S T u v a b A B L N M W x d h i I j p U V X Y q q' e e' K P : ℝ}

/-- U and V denote second orders X_S and X_T. X, Y denote their far orders. -/
theorem unmoved
    (hi : 0 ≤ i) (hh : 0 ≤ h) (hI : h ≤ I)
    (ha : a=(3-x)/2) (hb : b=(3+x)/2) (hL : L+B=W)
    (hu : u=p-i/2-j) (hv : v=p-i/2+j)
    (hs : s=(3-i)/2+j) (ht : t=(3-i)/2-j)
    (hS : s ≤ S) (hT : t ≤ T)
    (hM : W-d ≤ M) (hN : N=M+x+h) (hMN : M ≤ N)
    (hU : min (N+S) (2*b+v)-h ≤ U)
    (hV : min (M+T) (2*a-h+u-i) ≤ V)
    (hX : U+W*q' ≤ X) (hY : V+W*q ≤ Y)
    (hX' : X ≤ S+x+B+I+e-q+W*q') (hY' : Y ≤ T-x-h+L-2*I+e'-q'+W*q)
    (hK : K=min (W-2*d) (3-W+2*p)) :
    K-i ≤ (S-s+e-q)+(T-t+e'-q') := by
  have hK1 : K ≤ W-2*d := hK.trans_le (min_le_left _ _)
  have hK2 : K ≤ 3-W+2*p := hK.trans_le (min_le_right _ _)
  have h1 : (K+W)/2-h ≤ S-s+e-q+B+I := by
    rcases le_total (N+S) (2*b+v) with hr|hr
    · rw [min_eq_left hr] at hU
      linarith only [hU,hX,hX',hK1,hM,hN,hS,hh]
    rw [min_eq_right hr] at hU
    linarith only [hU,hX,hX',hK2,hb,hv,hs]
  have h2 : (K+W)/2-i ≤ T-t+e'-q'+L-2*I := by
    rcases le_total (M+T) (2*a-h+u-i) with hr|hr
    · rw [min_eq_left hr] at hV
      linarith only [hV,hY,hY',hK1,hM,hN,hT,hi,hMN]
    rw [min_eq_right hr] at hV
    linarith only [hV,hY,hY',hK2,ha,hu,ht]
  linarith only [h1,h2,hI,hL]

theorem lower
    (hw : 2 ≤ W) (hx : 0 ≤ x) (hx' : x ≤ 1) (hi : 0 ≤ i)
    (hb : b=(3+x)/2) (ha : a ≤ b) (hA : A ≤ b)
    (hS : s ≤ S) (hT : t ≤ T)
    (he : q ≤ e) (he' : q' ≤ e')
    (hK : K-i ≤ (S-s+e-q)+(T-t+e'-q')) (hK' : K ≤ 3)
    (hP : P=(W-b)*(S-s)+(W-a)*(T-t)+(W-b)*(e-q)+(W-A)*(e'-q')) :
    0 ≤ P ∧ K/2-3*x/2-i/2 ≤ P := by
  have h1 : (1-x)/2 ≤ W-b := by linarith only [hw,hb]
  have h2 : (1-x)/2 ≤ W-a := by linarith only [h1,ha]
  have h3 : (1-x)/2 ≤ W-A := by linarith only [h1,hA]
  have h4 : (1-x)/2*((S-s+e-q)+(T-t+e'-q')) ≤ P := by
    linarith only [hP,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hS),
      mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hT),
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr he),
      mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr he')]
  have h5 : 0 ≤ (1-x)/2 := by linarith only [hx']
  have h6 : 0 ≤ (S-s+e-q)+(T-t+e'-q') := by linarith only [he,he',hS,hT]
  refine ⟨(mul_nonneg h5 h6).trans h4,?_⟩
  linarith only [h4,
    mul_le_mul_of_nonneg_left hK h5,mul_le_mul_of_nonneg_left hK' hx,mul_nonneg hx hi]

#print axioms unmoved
#print axioms lower

end ThreeCubesResearch.IX.LossGain
