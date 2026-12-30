import Dec30QCFluxApprox

/-! Divisibility of the cubic and reduction of a Padé row at the origin. -/
namespace ThreeCubesResearch.QC

namespace Flux
open PowerSeries
open ICN.Thue (S ZS O ι ix coeff_O coeff_ι mem_O div_integral)
noncomputable section

local notation "δ" => PowerSeries.derivative ℚ


variable {l m a : ℚ} {r v w : S}

variable {P Q : Poly} {N x t y : ℚ} {j L : ℕ}

def Touch (a : ℚ) (r : S) (L : ℕ) (P Q : Poly) : Prop :=
  X^L ∣ val a Q*r-val a P

theorem Touch.mono {k : ℕ} (h : Touch a r L P Q) (hk : k≤L) : Touch a r k P Q :=
  dvd_trans (pow_dvd_pow X hk) h

theorem Touch.constant (h : Touch a r L P Q) (hL : 0 < L)
    (hr : constantCoeff r=0) : P.eval 0=0 := by
  have e := X_pow_dvd_iff.mp h 0 hL
  rw [map_sub,coeff_zero_eq_constantCoeff_apply,map_mul,hr,mul_zero,zero_sub,
    neg_eq_zero,coeff_val,pow_zero,one_mul,Polynomial.coeff_zero_eq_eval_zero] at e
  exact e

private theorem cubic_sub {R : Type*} [CommRing R] (l m z p q r : R) :
    q*r-p ∣ cubic l m z p q-q^3*cubic l m z r 1 := by
  refine ⟨12*l*z^2*q^2-12*(m+l^2*z)*q*(p+q*r) -
    (3*m^2+1-4*l^3)*(p^2+p*q*r+(q*r)^2)-12*q^2,?_⟩
  unfold cubic
  ring

theorem Touch.cubic (h : Touch a r L P Q) (hb : Branch l m a r v w)
    (ha : a≠0) : Polynomial.X^L ∣ E l m P Q := by
  have he := dvd_trans h (cubic_sub (C l) (C m) (C a*X) (val a P) (val a Q) r)
  rw [hb.root,mul_zero,sub_zero] at he
  rw [← val_dvd ha]
  unfold E Flux.cubic
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,val_X,val_C]
  exact he

theorem Touch.divide (ha : a≠0)
    (h : Touch a r (L+1) (Polynomial.X*P) (Polynomial.X*Q)) : Touch a r L P Q := by
  obtain ⟨T,ht⟩ := h
  rw [map_mul,map_mul,val_X,pow_succ] at ht
  have e : C a*(val a Q*r-val a P)=X^L*T := by
    apply mul_left_cancel₀ (X_ne_zero (R:=ℚ))
    linear_combination ht
  have hu : IsUnit (C a:S) :=
    isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_C]; exact isUnit_iff_ne_zero.mpr ha)
  exact hu.dvd_mul_left.mp ⟨T,e⟩

theorem Touch.scale (h : Touch a r L P Q) (c : ℚ) :
    Touch a r L (Polynomial.C c*P) (Polynomial.C c*Q) := by
  unfold Touch
  rw [map_mul,map_mul,mul_assoc,← mul_sub]
  exact dvd_mul_of_dvd_right h _

theorem Touch.not_pure (ha : a≠0) (h : Touch a r L P 0)
    (hd : P.natDegree < L) : P=0 := by
  unfold Touch at h
  rw [map_zero,zero_mul,zero_sub,dvd_neg,val_dvd ha] at h
  by_contra hn
  have bad := Polynomial.natDegree_le_of_dvd h hn
  rw [Polynomial.natDegree_X_pow] at bad
  omega

#print axioms Touch.constant
#print axioms Touch.cubic
#print axioms Touch.divide
#print axioms Touch.not_pure

end
end Flux

end ThreeCubesResearch.QC
