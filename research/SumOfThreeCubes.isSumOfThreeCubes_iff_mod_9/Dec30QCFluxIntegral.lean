import Dec30QCFluxRows

/-! The normalized rows incur an exponential denominator bound without a factorial. -/
namespace ThreeCubesResearch.QC

namespace Flux
open PowerSeries
open ICN.Thue (S ZS O ι ix coeff_O coeff_ι mem_O div_integral)
noncomputable section

local notation "δ" => PowerSeries.derivative ℚ


variable {l m a : ℚ} {r v w : S}

variable {p q : ℕ → Poly}

theorem reconstruct (h : Branch l m a r v w) (s : Scale l m a) {T P Q : S}
    (e₁ : T*(v*(Q*r-P))∈O)
    (e₂ : T*(C a*(w*(lp l m a r*P+lq l m a r*Q)))∈O) :
    24*T*C a*P∈O ∧ 24*T*C a*Q∈O := by
  obtain ⟨t,ht,hw⟩ := h.inv
  have hg : gg l m a r*v=12 := h.grad
  have hs : lq l m a r + r*lp l m a r=2*gg l m a r := matrix_det ..
  have eq : 24*T*C a*Q=
      T*(C a*(w*(lp l m a r*P+lq l m a r*Q)))*t*v +
      T*(v*(Q*r-P))*(C a*lp l m a r) := by
    linear_combination -T*C a*v*(lp l m a r*P+lq l m a r*Q)*hw -
      T*C a*v*Q*hs - 2*T*C a*Q*hg
  have hq : 24*T*C a*Q∈O := by
    rw [eq]
    exact O.add_mem (O.mul_mem (O.mul_mem e₂ ht) h.vin) (O.mul_mem e₁ h.left_int)
  refine ⟨?_,hq⟩
  have ep : 24*T*C a*P=24*T*C a*Q*r - 2*T*(v*(Q*r-P))*C a*gg l m a r := by
    linear_combination 2*T*C a*(Q*r-P)*hg
  rw [ep,mul_assoc (2:S) T]
  exact O.sub_mem (O.mul_mem hq h.int)
    (O.mul_mem (O.mul_mem (O.mul_mem (by simp) e₁) s.int) h.slope_int)

theorem Jet.integral (s : Jet l m p q) (u : Scale l m a)
    (hp : val a (p 0)∈O) (hq : val a (q 0)∈O) (j : ℕ) :
    24*(C a)^(2*j+1)*val a (p j)∈O ∧ 24*(C a)^(2*j+1)*val a (q j)∈O := by
  obtain ⟨r,v,w,h⟩ := u.branch
  have ea := (s.first h).integral u.den_mem
    (O.mul_mem h.vin (O.sub_mem (O.mul_mem hq h.int) hp)) j
  have ev : C a*(w*(lp l m a r*val a (p 0)+lq l m a r*val a (q 0)))∈O := by
    rw [mul_left_comm (C a) w,mul_add,←mul_assoc,←mul_assoc (C a) (lq l m a r)]
    exact O.mul_mem h.win (O.add_mem (O.mul_mem h.left_int hp)
      (O.mul_mem (O.mul_mem u.int h.right_int) hq))
  have eb := ((s.second h).constant a).integral u.den_mem ev j
  rw [pow_succ,← mul_assoc (24:S)]
  exact reconstruct h u ea eb

theorem Jet.contact (s : Jet l m p q) (u : Scale l m a)
    (h : Branch l m a r v w) {L : ℕ}
    (hf : X^L ∣ val a (q 0)*r-val a (p 0)) (j : ℕ) :
    X^(L-j) ∣ val a (q j)*r-val a (p j) := by
  have hc : IsUnit v := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    intro hv
    have bad := congrArg constantCoeff h.grad
    rw [map_mul,hv,mul_zero,map_ofNat] at bad
    norm_num at bad
  exact hc.dvd_mul_left.mp ((s.first h).contact u.nonzero
    (dvd_mul_of_dvd_right hf _) j)

#print axioms reconstruct
#print axioms Jet.integral
#print axioms Jet.contact

end
end Flux

end ThreeCubesResearch.QC
