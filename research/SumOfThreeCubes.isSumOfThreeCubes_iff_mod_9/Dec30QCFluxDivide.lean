import Dec30QCFluxVec

/-! Scaled divided derivatives preserve integrality and retain the available order of vanishing. -/
namespace ThreeCubesResearch.QC

namespace Flux
open PowerSeries
open ICN.Thue (S ZS O ι ix coeff_O coeff_ι mem_O div_integral)
noncomputable section

local notation "δ" => PowerSeries.derivative ℚ


variable {l m a : ℚ} {r v w : S}

def Divides (a : ℚ) (b : S) (f : ℕ → S) : Prop :=
  ∀ j : ℕ, C a*((j:S)+1)*f (j+1)=b*δ (f j)-(j:S)*δ b*f j

variable {b : S} {f : ℕ → S}

theorem Divides.normalize (h : Divides a b f) (j : ℕ) :
    (C a)^j*(j.factorial:S)*f j = b^j*(δ)^[j] (f 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have dh := congrArg (δ) ih
    simp only [Derivation.leibniz,Derivation.map_natCast,smul_eq_mul,
      PowerSeries.derivative_C,PowerSeries.derivative_pow,mul_zero,add_zero] at dh
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Function.iterate_succ_apply']
    have aux : b*((j:S)*b^(j-1))=(j:S)*b^j := by
      cases j with
      | zero => simp
      | succ j => rw [Nat.succ_sub_one,pow_succ]; ring
    rw [pow_succ (C a),pow_succ b]
    linear_combination (C a)^j*(j.factorial:S)*h j + b*dh -
      (j:S)*δ b*ih + δ b*((δ)^[j] (f 0))*aux

theorem Divides.constant (h : Divides a b f) (c : ℚ) :
    Divides a b (fun j => C c*f j) := by
  intro j
  simp only [Derivation.leibniz,smul_eq_mul,PowerSeries.derivative_C]
  linear_combination C c*h j

theorem factorial_ne (j : ℕ) : (j.factorial:S) ≠ 0 := by
  intro t
  have u := congrArg constantCoeff t
  rw [map_natCast,map_zero] at u
  exact j.factorial_ne_zero (by exact_mod_cast u)

theorem Divides.integral (h : Divides a b f)
    (hb : C a*b∈O) (hf : f 0∈O) (j : ℕ) :
    (C a)^(2*j)*f j∈O := by
  obtain ⟨g,hg,he⟩ := div_integral hf j
  have id : (C a)^(2*j)*f j=(C a*b)^j*g := by
    apply mul_left_cancel₀ (factorial_ne j)
    have hj := h.normalize j
    rw [he] at hj
    rw [two_mul,pow_add,mul_pow]
    linear_combination (C a)^j*hj
  rw [id]
  exact O.mul_mem (O.pow_mem hb j) hg

theorem C_ne (ha : a≠0) : (C a:S)≠0 := by
  intro hz
  have h := congrArg constantCoeff hz
  simp [ha] at h

theorem Divides.contact (h : Divides a b f) (ha : a≠0)
    {L : ℕ} (hf : X^L ∣ f 0) (j : ℕ) : X^(L-j) ∣ f j := by
  have u : X^(L-j) ∣ (δ)^[j] (f 0) := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_iterate_derivative,X_pow_dvd_iff.mp hf (i+j) (by omega),mul_zero]
  have hn : X^(L-j) ∣ (C a)^j*(j.factorial:S)*f j := by
    rw [h.normalize]
    exact dvd_mul_of_dvd_right u _
  have hc : IsUnit ((C a)^j*(j.factorial:S)) := by
    rw [isUnit_iff_constantCoeff,map_mul,map_pow,map_natCast,constantCoeff_C]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ ha)
      (by exact_mod_cast j.factorial_ne_zero))
  exact hc.dvd_mul_left.mp hn

#print axioms Divides.normalize
#print axioms Divides.integral
#print axioms Divides.contact

end
end Flux

end ThreeCubesResearch.QC
