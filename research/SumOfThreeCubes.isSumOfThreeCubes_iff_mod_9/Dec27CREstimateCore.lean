import Dec27CREstimateFactor

/-! Integer estimates after taking the three conjugate factors. -/
namespace ThreeCubesResearch.CubicBalance.CREstimate
open NormGrid EisensteinResidual QuadraticAlgebra

noncomputable section
variable {n C D r K : ℤ} {U : Vec ℤ} {T : Eis}

theorem trace_error (T X : Eis) (a e : ℤ)
    (h : ‖emb X-(a:ℂ)‖≤(e:ℝ)) (pK : 0≤K) (hk : T.norm≤K^2) :
    |(T*X).re+(T*X).im-(T.re+T.im)*a|≤2*K*e := by
  have nt : ‖emb T‖≤(K:ℝ) := by
    have k2 : (T.norm:ℝ)≤(K:ℝ)^2 := by exact_mod_cast hk
    have kp : 0≤(K:ℝ) := by exact_mod_cast pK
    nlinarith [norm_emb T]
  have h₀ := sum_abs (T*(X-(a:Eis)))
  have up : 2*‖emb (T*(X-(a:Eis)))‖≤2*(K:ℝ)*e := by
    rw [map_mul,map_sub,map_intCast,_root_.norm_mul,←mul_assoc]
    gcongr
  have h₁ := h₀.trans up
  have s : |(T*(X-(a:Eis))).re+(T*(X-(a:Eis))).im|≤2*K*e := by exact_mod_cast h₁
  rw [show (T*X).re+(T*X).im-(T.re+T.im)*a =
    (T*(X-(a:Eis))).re+(T*(X-(a:Eis))).im by simp [re_mul,im_mul];ring]
  exact s

def lead (C r : ℤ) := 3*C*r^2
def slack (C r : ℤ) := 12*C^2*|r|

theorem slack_small (hc : 0<C) (hr : 4*C≤|r|) : slack C r≤lead C r := by
  unfold slack lead
  have h := mul_le_mul_of_nonneg_left hr (show 0≤3*C*|r| by positivity)
  rw [show 3*C*|r| * |r|=3*C*r^2 by rw [mul_assoc,←sq,sq_abs]] at h
  linarith

theorem G_estimate (h : Data n C D U) (q : (|n|+2)*D<C) (hr : 4*C≤|r|) :
    |N n (G n C D r)-(C*lead C r)^3|≤7*(C*slack C r)*(C*lead C r)^2 := by
  have hc := h.cpos
  have pe := mul_le_mul_of_nonneg_left (slack_small hc hr) hc.le
  have a := estimate (n:=n) (lifted (liftE (G n C D r))) (by unfold lead;positivity) pe
    (by
      intro z hz
      convert G_small hz h q (r:=r) (by omega) using 1 <;>
        simp only [eva,lead,slack,Int.cast_mul,Int.cast_pow,Int.cast_abs,Int.cast_ofNat] <;>
        ring_nf)
  rw [←lifted_Z,←Int.cast_pow,←Int.cast_sub,Complex.norm_intCast] at a
  exact_mod_cast a

theorem P_estimate (h : Data n C D U) (q : (|n|+2)*D<C) (hr : 4*C≤|r|)
    (pK : 0≤K) (hk : T.norm≤K^2) :
    |(T*psi n C D r U).re+(T*psi n C D r U).im-(T.re+T.im)*(lead C r)^3|≤
      2*K*(7*slack C r*(lead C r)^2) := by
  have hc := h.cpos
  apply trace_error _ _ _ _ _ pK hk
  have a := estimate (n:=n) (lifted (block n C D r U))
    (by unfold lead;positivity) (slack_small hc hr) (by
      intro z hz
      simpa [lead,slack] using P_small hz h q (r:=r) (by omega))
  rw [←lifted_norm] at a
  simpa [psi] using a

#print axioms G_estimate
#print axioms P_estimate
end
end ThreeCubesResearch.CubicBalance.CREstimate
