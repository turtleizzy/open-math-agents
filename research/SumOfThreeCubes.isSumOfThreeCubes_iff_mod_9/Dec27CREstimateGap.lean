import Dec27CREstimateCore

/-! The trace error multiplied by the size of the inner parameter. -/
namespace ThreeCubesResearch.CubicBalance.CREstimate
open NormGrid EisensteinResidual QuadraticAlgebra

variable {n C D r K Y d : ℤ} {U : Vec ℤ} {T V : Eis}

theorem necessary (w : Row n C D r Y d T V U)
    (e : d=(T*V).re+(T*V).im) :
    N n (G n C D r)=D^3*T.norm*((T*psi n C D r U).re+(T*psi n C D r U).im) := by
  rw [w.factor,w.pair,e]
  rw [show T*((A n C D:Eis)^2*V)=(((A n C D)^2 : ℤ):Eis)*(T*V) by push_cast;ring]
  simp only [re_mul,im_mul,re_intCast,im_intCast,Int.cast_id]
  ring

theorem estimate_gap (w : Row n C D r Y d T V U) (h : Data n C D U)
    (q : (|n|+2)*D<C) (hr : 4*C≤|r|) (pK : 0≤K) (hk : T.norm≤K^2)
    (e : d=(T*V).re+(T*V).im) :
    |C^3-D^3*T.norm*(T.re+T.im)| * |r| ≤
      28*C*(C^3+2*D^3*T.norm*K) := by
  have hc := h.cpos
  have hd := h.dpos
  have hm := EisensteinResidual.norm_nonneg T
  have pr : 0 < |r| := by omega
  have nr := abs_pos.mp pr
  have hl : 0<lead C r := by unfold lead;positivity
  have a := G_estimate h q hr
  have b := P_estimate h q hr pK hk
  let u := (T*psi n C D r U).re+(T*psi n C D r U).im
  let s := T.re+T.im
  have t := necessary w e
  have p : 0≤D^3*T.norm := by positivity

  have aux : |C^3-D^3*T.norm*s| *(lead C r)^3 ≤
      7*slack C r*(lead C r)^2*(C^3+2*D^3*T.norm*K) := by
    calc
      _ = |(C^3-D^3*T.norm*s)*(lead C r)^3| := by
        rw [abs_mul,abs_of_pos (pow_pos hl 3)]
      _ = |(D^3*T.norm)*(u-s*(lead C r)^3) -
          (N n (G n C D r)-(C*lead C r)^3)| := by
        congr 1
        unfold u s
        linear_combination t
      _ ≤ |(D^3*T.norm)*(u-s*(lead C r)^3)|+
          |N n (G n C D r)-(C*lead C r)^3| := abs_sub ..
      _ ≤ (D^3*T.norm)*(2*K*(7*slack C r*(lead C r)^2))+
          7*(C*slack C r)*(C*lead C r)^2 := by
        rw [abs_mul,abs_of_nonneg p]
        exact add_le_add (mul_le_mul_of_nonneg_left b p) a
      _ = _ := by ring
  have mul : slack C r * |r|=4*C*lead C r := by
    unfold slack lead
    rw [mul_assoc,←sq,sq_abs]
    ring
  apply le_of_mul_le_mul_right _ (pow_pos hl 3)
  calc
    _ = |r| * (|C^3-D^3*T.norm*s| * (lead C r)^3) := by unfold s;ring
    _ ≤ |r| * (7*slack C r*(lead C r)^2*(C^3+2*D^3*T.norm*K)) :=
      mul_le_mul_of_nonneg_left aux pr.le
    _ = _ := by linear_combination 7*(lead C r)^2*(C^3+2*D^3*T.norm*K)*mul

#print axioms estimate_gap
end ThreeCubesResearch.CubicBalance.CREstimate
