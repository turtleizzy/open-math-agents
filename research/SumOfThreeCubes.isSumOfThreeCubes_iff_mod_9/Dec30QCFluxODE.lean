import Dec30QCFluxVal

/-! Differential equations for the small branch, the inverse gradient and the square root. -/
namespace ThreeCubesResearch.QC

namespace Flux
open PowerSeries
open ICN.Thue (S ZS O ι ix coeff_O coeff_ι mem_O div_integral)
noncomputable section

local notation "δ" => PowerSeries.derivative ℚ


variable {l m a : ℚ} {r v w : S}

theorem delta_num (n : ℕ) [n.AtLeastTwo] : δ ofNat(n)=0 := by
  rw [← map_ofNat C n,PowerSeries.derivative_C]

def gg (l m a : ℚ) (r : S) := slope (C l) (C m) (C a*X) r 1
def lp (l m a : ℚ) (r : S) := vecP (C l) (C m) (C a*X) r
def lq (l m a : ℚ) (r : S) := vecQ (C l) (C m) (C a*X) r

theorem grad_ne (h : Branch l m a r v w) : gg l m a r ≠ 0 := by
  have e : gg l m a r*v=12 := h.grad
  intro hz
  rw [hz,zero_mul] at e
  have t := congrArg constantCoeff e
  rw [map_zero,map_ofNat] at t
  norm_num at t

theorem grad_root (h : Branch l m a r v w) :
    gg l m a r*δ r = -12*C a*(C a*X-C l*r)^2 := by
  have e := congrArg (δ) h.root
  unfold cubic at e
  unfold gg slope
  simp only [map_add,map_sub,PowerSeries.derivative_pow,Derivation.leibniz,
    PowerSeries.derivative_X,PowerSeries.derivative_C,PowerSeries.derivative_one,
    delta_num,smul_eq_mul] at e
  norm_num at e
  linear_combination e

theorem Branch.dr (h : Branch l m a r v w) :
    val a (D l m)*δ r = C a*(val a (U l m)+val a (V l m)*r+val a (W l m)*r^2) := by
  apply mul_left_cancel₀ (grad_ne h)
  have f := connection (C l) (C m) (C a*X) r 1
  rw [h.root,mul_zero] at f
  rw [val_D,val_U,val_V,val_W]
  have g := grad_root h
  unfold gg at *
  linear_combination discr (C l) (C m) (C a*X)*g - C a*f

theorem Branch.dgrad (h : Branch l m a r v w) :
    val a (D l m)*δ (gg l m a r) =
      C a*(val a (B l m)+val a (W l m)*r)*gg l m a r := by
  have e : δ (gg l m a r) =
      24*((C l)^2*r-C l*(C a*X))*C a+2*vecP (C l) (C m) (C a*X) r*δ r := by
    unfold gg slope vecP
    simp only [map_add,map_sub,map_neg,PowerSeries.derivative_pow,Derivation.leibniz,
      PowerSeries.derivative_X,PowerSeries.derivative_C,PowerSeries.derivative_one,
      delta_num,smul_eq_mul]
    norm_num
    ring
  have f := deriv_slope (C l) (C m) (C a*X) r
  rw [h.root,mul_zero,add_zero] at f
  have g := h.dr
  rw [val_U,val_V,val_W,val_D] at g
  rw [e,val_D,val_B,val_W]
  unfold fieldY at f
  unfold gg
  linear_combination C a*f + 2*vecP (C l) (C m) (C a*X) r*g

theorem Branch.dv (h : Branch l m a r v w) :
    val a (D l m)*δ v = -C a*(val a (B l m)+val a (W l m)*r)*v := by
  have eg : gg l m a r*v=12 := h.grad
  have e := congrArg (δ) eg
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,delta_num] at e
  apply mul_left_cancel₀ (grad_ne h)
  linear_combination val a (D l m)*e - v*h.dgrad

theorem Branch.dw (h : Branch l m a r v w) :
    val a (D l m)*δ w = -C a*(2*val a (B l m)-val a (V l m))*w := by
  have ew : w^2*val a (D l m)=C ((D l m).eval 0) := by rw [val_D]; exact h.sq
  have e := congrArg (δ) ew
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_pow,
    PowerSeries.derivative_C,val_der_D] at e
  norm_num at e
  have hw : w ≠ 0 := by
    obtain ⟨v',_,hv⟩ := h.inv
    intro hz
    rw [hz,zero_mul] at hv
    exact zero_ne_one hv
  apply mul_left_cancel₀ (mul_ne_zero (show (2:S)≠0 by
    intro hz
    have u := congrArg constantCoeff hz
    rw [map_ofNat,map_zero] at u
    norm_num at u) hw)
  linear_combination e

#print axioms Branch.dr
#print axioms Branch.dgrad
#print axioms Branch.dv
#print axioms Branch.dw

end
end Flux

end ThreeCubesResearch.QC
