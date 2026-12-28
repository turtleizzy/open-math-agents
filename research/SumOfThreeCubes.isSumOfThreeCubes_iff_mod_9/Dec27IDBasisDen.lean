import Mathlib

/-! Normalization of two rational complementary factors whose product is integral. -/

namespace ThreeCubesResearch.ID.Basis

variable {A B : ℚ} {s k m : ℤ}

theorem numerator (he : A*B=m) : (B.den:ℤ) ∣ A.num := by
  have h : A.num*B.num=m*A.den*B.den := by
    have hq : (A.num:ℚ)*B.num=(m:ℚ)*A.den*B.den := by
      rw [←Rat.den_mul_eq_num,←Rat.den_mul_eq_num,←he]
      ring
    exact_mod_cast hq
  apply B.isCoprime_num_den.symm.dvd_of_dvd_mul_right
  rw [h]
  exact dvd_mul_left _ _

theorem den_coprime (he : A*B=m) : A.den.Coprime B.den := by
  have h := Int.natAbs_dvd_natAbs.mpr (numerator he)
  rw [Int.natAbs_natCast] at h
  exact (Nat.Coprime.of_dvd_left h A.reduced).symm

theorem den_dvd (he : A*B=m) (hk : A*B*(2*s-A-B)=k) :
    (A.den:ℤ) ∣ m := by
  have hq : m*((A.num:ℚ)*B.den+B.num*A.den)=
      (2*(s:ℚ)*m-k)*A.den*B.den := by
    rw [←Rat.den_mul_eq_num,←Rat.den_mul_eq_num,←he]
    linear_combination -(A.den:ℚ)*B.den*hk
  have h : m*(A.num*B.den+B.num*A.den)=
      (2*s*m-k)*A.den*B.den := by exact_mod_cast hq
  have ha : IsCoprime (A.den:ℤ) (B.den:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact den_coprime he
  apply (A.isCoprime_num_den.symm.mul_right ha).dvd_of_dvd_mul_right
  refine ⟨(2*s*m-k)*B.den-m*B.num,?_⟩
  linear_combination h

theorem pair_den (he : A*B=m) (hk : A*B*(2*s-A-B)=k) :
    A.den.Coprime B.den ∧ A.den*B.den ∣ m.natAbs := by
  have hc := den_coprime he
  refine ⟨hc,hc.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
  · simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (den_dvd he hk)
  have he' : B*A=m := by rw [mul_comm];exact he
  have hk' : B*A*(2*s-B-A)=k := by linear_combination hk
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (den_dvd he' hk')

#print axioms numerator
#print axioms den_coprime
#print axioms den_dvd
#print axioms pair_den
end ThreeCubesResearch.ID.Basis
