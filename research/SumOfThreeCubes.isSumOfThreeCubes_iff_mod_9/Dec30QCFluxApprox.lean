import Dec30QCFluxPicard

/-! A real size estimate for every formally accurate row, using only rational inequalities. -/
namespace ThreeCubesResearch.QC

namespace Flux
open PowerSeries
open ICN.Thue (S ZS O ι ix coeff_O coeff_ι mem_O div_integral)
noncomputable section

local notation "δ" => PowerSeries.derivative ℚ


variable {l m a : ℚ} {r v w : S}

variable {P Q : Poly} {N x t y : ℚ} {j L : ℕ}

theorem coe_dvd_iff : X^L ∣ (P:S) ↔ Polynomial.X^L ∣ P := by
  simp only [X_pow_dvd_iff,Polynomial.X_pow_dvd_iff,Polynomial.coeff_coe]

theorem Branch.errors {P' : Poly} (h : Branch l m a r v w)
    (hf : X^L ∣ val a Q*r-val a P)
    (he : X^(L+1) ∣ r-(P':S)) :
    Polynomial.X^L ∣ scaled a P-scaled a Q*P' ∧
    Polynomial.X^L ∣ P'-step l m a P' := by
  have hp := dvd_trans (pow_dvd_pow X (show L ≤ L+1 by omega)) he
  have hq := dvd_trans (pow_dvd_pow X (show L ≤ L+1+1 by omega)) (h.increase he)
  have hd (R T : Poly) :
      ((R-T:Poly):S)=(R:S)-(T:S) :=
    map_sub Polynomial.coeToPowerSeries.ringHom R T
  constructor
  · rw [← coe_dvd_iff,hd,show ((scaled a Q*P':Poly):S)=val a Q*(P':S) from
      map_mul Polynomial.coeToPowerSeries.ringHom (scaled a Q) P',← val_def]
    convert dvd_sub (dvd_mul_of_dvd_right hp (val a Q)) hf using 1
    ring
  rw [← coe_dvd_iff,hd]
  convert dvd_sub hq hp using 1
  ring

theorem eval_scaled (a x : ℚ) (P : Poly) : (scaled a P).eval x=P.eval (a*x) := by
  change (P.comp (Polynomial.C a*Polynomial.X)).eval x=_
  rw [Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]

theorem Region.step_gap (u : Region l m a N) (ht : 0≤t) (ht' : t≤1)
    (hx : |x| ≤ rad N*t) (hy : |y| ≤ rad N)
    (hp : mass (rad N) P ≤ rad N)
    (hd : Polynomial.X^L ∣ P-step l m a P) :
    |P.eval x-y| ≤ 4*t^L + |cubic l m (a*x) y 1| := by
  have hr := u.rad_pos.le
  have hx' := hx.trans (mul_le_of_le_one_right hr ht')
  have he := u.gap hx' ((eval_mass hr hx' P).trans hp) hy
  have h₁ := eval_tail hr ht ht' hx hd
  rw [Polynomial.eval_sub] at h₁
  have hu := (mass_sub hr P (step l m a P)).trans
    (add_le_add (hp.trans u.rad_le) ((u.step_mass hp).trans u.rad_le))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hu (pow_nonneg ht _))
  rw [← eval_step,abs_mul,abs_of_pos (show (0:ℚ)<12 by norm_num)] at he
  linarith [abs_nonneg (cubic l m (a*x) y 1)]

theorem Branch.pade (h : Branch l m a r v w) (u : Region l m a N)
    (hf : X^L ∣ val a Q*r-val a P)
    (ht : 0≤t) (ht' : t≤1) (hx : |x| ≤ rad N*t) (hy : |y| ≤ rad N)
    {H : ℚ} (hp : mass 1 P ≤ H) (hq : mass 1 Q ≤ H) :
    |P.eval (a*x)-y*Q.eval (a*x)| ≤ H*(6*t^L + |cubic l m (a*x) y 1|) := by
  obtain ⟨R,hr,he⟩ := h.approx u L
  obtain ⟨h₁,h₂⟩ := h.errors hf he
  have h₃ := u.step_gap ht ht' hx hy hr h₂
  have hz := u.rad_pos.le
  have h₄ := (mass_scaled hz u.scaled P).trans hp
  have h₅ := (mass_scaled hz u.scaled Q).trans hq
  have q := (eval_mass hz (hx.trans (mul_le_of_le_one_right hz ht')) (scaled a Q)).trans h₅
  rw [eval_scaled] at q
  have h₆ := (mass_sub hz _ _).trans
    (add_le_add h₄ (prod_sup hz h₅ (hr.trans u.rad_le)))
  have h₇ := (eval_tail hz ht ht' hx h₁).trans
    (mul_le_mul_of_nonneg_right h₆ (pow_nonneg ht _))
  rw [Polynomial.eval_sub,Polynomial.eval_mul,eval_scaled,eval_scaled] at h₇
  have h₈ := mul_le_mul q h₃ (abs_nonneg _) ((mass_nonneg zero_le_one Q).trans hq)
  rw [← abs_mul] at h₈
  rw [show P.eval (a*x)-y*Q.eval (a*x) =
    (P.eval (a*x)-Q.eval (a*x)*R.eval x)+Q.eval (a*x)*(R.eval x-y) by ring]
  exact ((abs_add_le _ _).trans (add_le_add h₇ h₈)).trans (le_of_eq (by ring))

#print axioms Branch.errors
#print axioms Region.step_gap
#print axioms Branch.pade

end
end Flux

end ThreeCubesResearch.QC
