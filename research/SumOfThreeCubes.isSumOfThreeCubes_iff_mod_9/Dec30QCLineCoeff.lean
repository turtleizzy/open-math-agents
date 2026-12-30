import Dec30QCLineChoose

/-! The two cubic-character indicators and the cubic for the excluded points. -/
namespace ThreeCubesResearch.QC

namespace Line
open Polynomial

variable {p m : ℕ}

noncomputable def charpoly (m : ℕ) (u : ZMod p) (F : (ZMod p)[X]) :=
  F^(2*m) + C u * F^m + C (u^2)

noncomputable def windows (m : ℕ) (u v : ZMod p) :=
  charpoly m v (X+1)*charpoly m u X

noncomputable def avoid (p : ℕ) : (ZMod p)[X] := 1+C 2*X+C 2*X^2+X^3

variable [Fact p.Prime]

theorem coeff_low (v : ZMod p) {j : ℕ} (hj : 0<j) :
    (charpoly m v (X+1)).coeff j=low p m j+mid m v j := by
  simp only [charpoly,coeff_add,coeff_C_mul,coeff_C,coeff_X_add_one_pow,low,mid,
    if_neg hj.ne',add_zero]

theorem coeff_high (v : ZMod p) {j : ℕ} (hj : 0<j) :
    (charpoly m v (X+1)).coeff (m+j)=((2*m).choose (m+j):ZMod p) := by
  rw [coeff_low v (by omega)]
  simp [low,mid,Nat.choose_eq_zero_of_lt (show m<m+j by omega)]

theorem window (u v : ZMod p) {j : ℕ} (hj : 0<j) (h : j<m) :
    (windows m u v).coeff (m+j)=u*comb (low p m) (mid m v) (high m u) j := by
  unfold windows
  have ht : charpoly m u X = X^(2*m)+C u * X^m+C (u^2) := rfl
  rw [ht,mul_add,mul_add,←mul_assoc _ (C u),coeff_add,coeff_add,
    coeff_mul_X_pow',coeff_mul_X_pow',if_neg (by omega),if_pos (by omega),
    show m+j-m=j by omega,coeff_mul_C,coeff_mul_C,coeff_low _ hj,coeff_high _ hj]
  unfold high comb
  ring

theorem avoid_coeff (F : (ZMod p)[X]) (j : ℕ) :
    (F * avoid p).coeff (j+3)=span4 F.coeff j := by
  simp only [avoid,span4,mul_add,mul_one,←mul_assoc F (C _),coeff_add,
    show j+3=j+2+1 by omega,coeff_mul_X,coeff_mul_C]
  rw [show j+2+1=j+1+2 by omega,coeff_mul_X_pow,coeff_mul_C,
      show j+1+2=j+3 by omega,coeff_mul_X_pow]
  ring

theorem combined (u v : ZMod p) {j : ℕ} (hj : 0<j) (h : j+3<m) :
    (windows m u v * avoid p).coeff (m+j+3) =
      u*span4 (comb (low p m) (mid m v) (high m u)) j := by
  rw [avoid_coeff]
  unfold span4
  rw [add_assoc m j 3,add_assoc m j 2,add_assoc m j 1,
      window u v (by omega) (by omega),window u v (by omega) (by omega),
      window u v (by omega) (by omega),window u v hj (by omega)]
  ring

#print axioms combined

end Line

end ThreeCubesResearch.QC
