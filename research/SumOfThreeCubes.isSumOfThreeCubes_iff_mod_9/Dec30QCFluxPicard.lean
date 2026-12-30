import Dec30QCFluxGap

/-! Polynomial approximations with bounded weight and arbitrarily high formal contact. -/
namespace ThreeCubesResearch.QC

namespace Flux
open PowerSeries
open ICN.Thue (S ZS O ι ix coeff_O coeff_ι mem_O div_integral)
noncomputable section

local notation "δ" => PowerSeries.derivative ℚ


variable {l m a : ℚ} {r v w : S}

variable {P Q : Poly} {N x t y : ℚ} {j L : ℕ}

def iterate (l m a : ℚ) (s : S) : S :=
  C (-a^3/3)*X^3 + C (l*a^2)*X^2*s -
    (C m+C (l^2*a)*X)*s^2 - C (kappa l m)*s^3

theorem iterate_coe (l m a : ℚ) (P : Poly) :
    iterate l m a P = (step l m a P : S) := by
  change _ = Polynomial.coeToPowerSeries.ringHom (step ..)
  unfold iterate step
  simp only [map_add,map_sub,map_mul,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X,Polynomial.coe_C]

theorem Branch.fix (h : Branch l m a r v w) : iterate l m a r=r := by
  have g := h.root
  unfold cubic at g
  have e : 3*C (-a^3/3)= -(C a)^3 := by
    rw [← map_ofNat C 3,← map_mul,← map_pow,← map_neg]
    congr 1
    ring
  have f : 12*C (kappa l m)=3*(C m)^2+1-4*(C l)^3 := by
    have u : 12*kappa l m=3*m^2+1-4*l^3 := by unfold kappa; ring
    simpa only [map_mul,map_pow,map_ofNat,map_one,map_add,map_sub] using congrArg (C (R:=ℚ)) u
  have hn : (12:S)≠0 := by
    intro hz
    have t := congrArg constantCoeff hz
    rw [map_ofNat,map_zero] at t
    norm_num at t
  apply mul_left_cancel₀ hn
  unfold iterate
  rw [map_mul,map_pow,map_mul,map_pow]
  linear_combination -g + 4*X^3*e - r^3*f

theorem Branch.increase (h : Branch l m a r v w)
    (hj : X^(j+1) ∣ r-(P:S)) :
    X^(j+1+1) ∣ r-(step l m a P:S) := by
  have hp : constantCoeff (P:S)=0 := by
    have t := X_pow_dvd_iff.mp hj 0 (by omega)
    rwa [map_sub,coeff_zero_eq_constantCoeff_apply,h.root_zero,
      zero_sub,neg_eq_zero,coeff_zero_eq_constantCoeff_apply] at t
  let b := C (l*a^2)*X^2-(C m+C (l^2*a)*X)*(r+(P:S)) -
    C (kappa l m)*(r^2+r*(P:S)+(P:S)^2)
  have hb : X ∣ b := X_dvd_iff.mpr (by simp [b,h.root_zero,hp])
  have e : r-(step l m a P:S)=(r-(P:S))*b := by
    rw [← iterate_coe]
    conv_lhs => lhs; rw [← h.fix]
    unfold iterate b
    ring
  rw [e,pow_succ]
  exact mul_dvd_mul hj hb

theorem Branch.approx (h : Branch l m a r v w) (u : Region l m a N) (j : ℕ) :
    ∃ P : Poly, mass (rad N) P≤rad N ∧ X^(j+1) ∣ r-(P:S) := by
  induction j with
  | zero =>
    refine ⟨0,by simpa using u.rad_pos.le,?_⟩
    simp [X_dvd_iff,h.root_zero]
  | succ j ih =>
    obtain ⟨P,hp,he⟩ := ih
    exact ⟨step l m a P,u.step_mass hp,h.increase he⟩

theorem Branch.coeff (h : Branch l m a r v w) (u : Region l m a N) (j : ℕ) :
    |PowerSeries.coeff j r| ≤ (N^2)^j := by
  obtain ⟨P,hp,he⟩ := h.approx u j
  have e := X_pow_dvd_iff.mp he j (by omega)
  rw [map_sub,Polynomial.coeff_coe,sub_eq_zero] at e
  have q := (coeff_mass u.rad_pos.le P j).trans (hp.trans u.rad_le)
  rw [rad,div_pow,one_pow,← mul_div_assoc,mul_one] at q
  have := u.pos
  rw [e]
  exact ((div_le_iff₀ (by positivity)).mp q).trans (by simp)

#print axioms Branch.fix
#print axioms Branch.approx
#print axioms Branch.coeff

end
end Flux

end ThreeCubesResearch.QC
