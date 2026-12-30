import Dec30QCFluxODE

/-! The second formal row obeys the same matrix equation. -/
namespace ThreeCubesResearch.QC

namespace Flux
open PowerSeries
open ICN.Thue (S ZS O ι ix coeff_O coeff_ι mem_O div_integral)
noncomputable section

local notation "δ" => PowerSeries.derivative ℚ


variable {l m a : ℚ} {r v w : S}

theorem Branch.dlp (h : Branch l m a r v w) :
    val a (D l m)*δ (lp l m a r) =
      C a*((val a (B l m)-val a (V l m))*lp l m a r + val a (W l m)*lq l m a r) := by
  have e : δ (lp l m a r) =
      12*(C l)^2*C a+3*(3*(C m)^2+1-4*(C l)^3)*δ r := by
    unfold lp vecP
    simp only [map_add,map_sub,PowerSeries.derivative_pow,Derivation.leibniz,
      PowerSeries.derivative_X,PowerSeries.derivative_C,PowerSeries.derivative_one,
      delta_num,smul_eq_mul]
    norm_num
    ring
  have f := deriv_vecP (C l) (C m) (C a*X) r
  have g := h.dr
  rw [val_U,val_V,val_W,val_D] at g
  rw [e,val_D,val_B,val_V,val_W]
  unfold fieldY at f
  unfold lp lq
  linear_combination C a*f + 3*(3*(C m)^2+1-4*(C l)^3)*g

theorem Branch.dlq (h : Branch l m a r v w) :
    val a (D l m)*δ (lq l m a r) =
      C a*(val a (B l m)*lq l m a r-val a (U l m)*lp l m a r) := by
  have e : δ (lq l m a r) =
      (36*(C l)^2*r-48*C l*(C a*X))*C a+
      (36*(C m+(C l)^2*(C a*X))+6*(3*(C m)^2+1-4*(C l)^3)*r)*δ r := by
    unfold lq vecQ
    simp only [map_add,map_sub,PowerSeries.derivative_pow,Derivation.leibniz,
      PowerSeries.derivative_X,PowerSeries.derivative_C,PowerSeries.derivative_one,
      delta_num,smul_eq_mul]
    norm_num
    ring
  have f := deriv_vecQ (C l) (C m) (C a*X) r
  rw [h.root,mul_zero,add_zero] at f
  have g := h.dr
  rw [val_U,val_V,val_W,val_D] at g
  rw [e,val_D,val_B,val_U]
  unfold fieldY at f
  unfold lp lq
  linear_combination C a*f +
    (36*(C m+(C l)^2*(C a*X))+6*(3*(C m)^2+1-4*(C l)^3)*r)*g

#print axioms Branch.dlp
#print axioms Branch.dlq

end
end Flux

end ThreeCubesResearch.QC
