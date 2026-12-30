import Dec30QCJetFactor

/-! At precision nine, the derivative test controls all terms of degree prime to three. -/
namespace ThreeCubesResearch.QC

namespace Jet

open Polynomial

variable {R : Type*} [CommRing R] [CharP R 9] {A B : R[X]}

theorem nine : (9:R[X])=0 := by
  have h := congrArg (C : R →+* R[X]) (CharP.cast_eq_zero R 9)
  rw [map_natCast,map_zero] at h
  norm_num at h
  exact h

theorem three_ne : (3:R) ≠ 0 := by
  have h : ¬(9:ℕ) ∣ 3 := by decide
  simpa using mt (CharP.cast_eq_zero_iff R 9 3).mp h

private theorem times_index {i : ℕ} {a : R} (hi : ¬3 ∣ i)
    (h : 3*a*(i:R)=0) : 3*a=0 := by
  have h₉ : (9:R)=0 := CharP.ofNat_eq_zero R 9
  have hs : i=3*(i/3)+1 ∨ i=3*(i/3)+2 := by omega
  rcases hs with he|he
  · rw [he] at h
    push_cast at h
    linear_combination h-a*(↑(i/3):R)*h₉
  rw [he] at h
  push_cast at h
  linear_combination -h+a*((↑(i/3):R)+1)*h₉

theorem supported (hd : 3*derivative A=0) {i : ℕ} (hi : ¬3 ∣ i) :
    3*A.coeff i=0 := by
  cases i with
  | zero => exact (hi (dvd_zero _)).elim
  | succ k =>
    have h := congrArg (fun f : R[X] => f.coeff k) hd
    apply times_index hi
    simpa only [coeff_ofNat_mul,coeff_zero,coeff_derivative,← Nat.cast_succ,mul_assoc] using h

theorem project (hd : 3*derivative A=0) :
    3*expand R 3 (contract 3 A)=3*A := by
  ext i
  rw [coeff_ofNat_mul,coeff_ofNat_mul,coeff_expand (by decide : 0 < 3)]
  split
  · rename_i h
    rw [coeff_contract (by decide : 3 ≠ 0),Nat.div_mul_cancel h]
  rename_i h
  rw [mul_zero,supported hd h]

theorem leading (ha : IsUnit A.leadingCoeff) (hd : 3*derivative A=0) :
    IsUnit (contract 3 A).leadingCoeff ∧ (contract 3 A).natDegree*3=A.natDegree := by
  have he : 3 ∣ A.natDegree := by
    by_contra h
    apply three_ne (R:=R)
    apply ha.mul_right_cancel
    simpa using supported hd h
  have ht : (contract 3 A).coeff (A.natDegree/3)=A.leadingCoeff := by
    rw [coeff_contract (by decide : 3 ≠ 0),Nat.div_mul_cancel he,coeff_natDegree]
  have hn : (contract 3 A).natDegree=A.natDegree/3 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro N hN
      rw [coeff_contract (by decide : 3 ≠ 0)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [ht]
    intro h
    apply three_ne (R:=R)
    apply ha.mul_right_cancel
    rw [h,mul_zero,mul_zero]
  rw [← hn,coeff_natDegree] at ht
  exact ⟨by rwa [ht],by rw [hn,Nat.div_mul_cancel he]⟩

#print axioms supported
#print axioms project
#print axioms leading

end Jet

end ThreeCubesResearch.QC
