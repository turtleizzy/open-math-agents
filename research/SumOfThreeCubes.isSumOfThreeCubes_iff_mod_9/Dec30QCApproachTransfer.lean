import Dec30QCExactIff

/-! Clearing the two affine charts costs only constants depending on the level and the fixed exponents. -/
namespace ThreeCubesResearch.QC

namespace Approach

theorem clear_one {A B C F U : ℤ} {m : ℕ} (he : B ∣ C-A*U)
    (hf : A^m ∣ B*F) : A^m ∣ C^m*F := by
  have hm : A*U ≡ C [ZMOD B] := Int.modEq_iff_dvd.mpr he
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp (hm.pow m)
  rw [mul_pow] at hv
  rw [show C^m*F=A^m*(U^m*F)+v*(B*F) by linear_combination F*hv]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hf _)

theorem clear_power {A B C F U : ℤ} {m a : ℕ} (he : B ∣ C-A*U)
    (hf : A^m ∣ B^a*F) : A^m ∣ (C^m)^a*F := by
  induction a generalizing F with
  | zero => simpa using hf
  | succ a ih =>
    rw [pow_succ',mul_assoc] at hf
    have h := clear_one he hf
    rw [← mul_assoc,mul_comm (C^m),mul_assoc] at h
    rw [pow_succ,mul_assoc]
    exact ih h

end Approach

namespace Center.Seed

variable {n p b c d t v : ℤ}

theorem near_b (hi : Seed n p b c d t v) :
    ∃ u : ℤ, b ∣ 3*n-det3 n p b c d t v*u := by
  obtain ⟨a,m,hm⟩ := hi.pivot_unit
  exact ⟨p*m,3*n*a-9*b^4*t^2*m,by linear_combination -3*n*hm-m*hi.det_form⟩

theorem clear_charts (hi : Seed n p b c d t v) (hd : Allowed b c d n)
    {F : ℤ} {m u a k : ℕ}
    (hJ : det3 n p b c d t v ^ m ∣ (b*d)^a*F)
    (hD : d^u ∣ (b*c*p)^k*F) :
    det3 n p b c d t v ^ m*d^u ∣ ((3*n)^m)^a*2^k*F := by
  have he := dvd_trans (dvd_outer d) hd.2
  have hu := hi.det_unit hd.1 he
  apply hu.symm.pow.mul_dvd
  · obtain ⟨s,hs⟩ := hi.near_b
    rw [mul_pow,mul_comm (b^a),mul_assoc] at hJ
    have hj := Approach.clear_power hs (hu.symm.pow.dvd_of_dvd_mul_left hJ)
    rw [mul_comm _ (2^k),mul_assoc]
    exact dvd_mul_of_dvd_right hj _
  obtain ⟨e,r,hr,hev,hc,_⟩ := hi.separate hd.1 he
  rw [hr,mul_assoc e,mul_pow,mul_comm (e^k),mul_assoc] at hD
  have hw := (hc.mul_left hi.pd).symm.pow.dvd_of_dvd_mul_left hD
  rw [mul_assoc]
  exact dvd_mul_of_dvd_right (dvd_trans hw (mul_dvd_mul_right (pow_dvd_pow_of_dvd hev k) _)) _

#print axioms Approach.clear_one
#print axioms Approach.clear_power
#print axioms near_b
#print axioms clear_charts

end Center.Seed

end ThreeCubesResearch.QC
