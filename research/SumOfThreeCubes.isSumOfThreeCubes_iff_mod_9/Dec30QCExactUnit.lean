import Dec30QCExactFactor

/-! Every allowed extra denominator is coprime to the determinant. -/
namespace ThreeCubesResearch.QC

namespace Center

namespace Seed

variable {n p b c d t v : ℤ}

theorem odd_det (hi : Seed n p b c d t v) (hd : 2 ∣ d) (hn : ¬2 ∣ n)
    (he : d ∣ theta b c n) : ¬2 ∣ det3 n p b c d t v := by
  intro hj
  have hu := even_bc hd hn he
  obtain ⟨r,hr⟩ := hu
  have hu : 2 ∣ b*c := ⟨r,hr⟩
  have ht := (hi.half hr hd).of_mul_left_right.symm.of_isCoprime_of_dvd_left hd
  have hv : 2 ∣ b^3*v := by
    apply (show IsCoprime (2:ℤ) (9*t^2) from
      (Int.prime_two.coprime_iff_not_dvd.mpr (by decide)).mul_right ht.pow_right).dvd_of_dvd_mul_left
    rw [show 9*t^2*(b^3*v)=b*det3 n p b c d t v+(b*c)*(3*p*n*(p^2+6*b*c*t))+
      d*(3*n^2*d^2*b*c^4) by unfold det3 J;ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hj _) (dvd_mul_of_dvd_left hu _))
      (dvd_mul_of_dvd_left hd _)
  have hb : 2 ∣ b := by
    apply Int.prime_two.dvd_of_dvd_pow (n:=6)
    rw [show b^6=p*(b^3*v)+n*(b*c)^3 by linear_combination -b^3*hi.input]
    exact dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right (dvd_pow hu (by decide : 3 ≠ 0)) _)
  apply Int.prime_two.not_isUnit
  apply hi.bc.isUnit_of_dvd' hb
  apply Int.prime_two.dvd_of_dvd_pow (n:=3)
  have hp := hi.pd.symm.of_isCoprime_of_dvd_left hd
  apply (show IsCoprime (2:ℤ) (5*n*p^3) from
    ((Int.prime_two.coprime_iff_not_dvd.mpr (by decide)).mul_right
      (Int.prime_two.coprime_iff_not_dvd.mpr hn)).mul_right hp.pow_right).dvd_of_dvd_mul_left
  rw [show 5*n*p^3*c^3=9*c^2*det3 n p b c d t v-2*(2*b^3*p^3)-
    d^3*tailJ n p c d v by linear_combination -hi.det_expand]
  exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hj _) (dvd_mul_right _ _))
    (dvd_mul_of_dvd_left (dvd_pow hd (by decide : 3 ≠ 0)) _)

set_option maxHeartbeats 420000

theorem det_unit (hi : Seed n p b c d t v) (hn : 2 ∣ d → ¬2 ∣ n)
    (he : d ∣ theta b c n) : IsCoprime d (det3 n p b c d t v) := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro q hq hd hj
  have hd' : (q:ℤ) ∣ d := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  have hj' : (q:ℤ) ∣ det3 n p b c d t v :=
    Int.natAbs_dvd_natAbs.mp (by simpa using hj)
  have hq' := Nat.prime_iff_prime_int.mp hq
  have h₀ : (q:ℤ) ∣ 4*b^3+5*n*c^3 := by
    apply (show IsCoprime (q:ℤ) (p^3) from
      (hi.pd.symm.of_isCoprime_of_dvd_left hd').pow_right).dvd_of_dvd_mul_left
    rw [show p^3*(4*b^3+5*n*c^3)=9*c^2*det3 n p b c d t v-d^3*tailJ n p c d v by
      linear_combination -hi.det_expand]
    exact dvd_sub (dvd_mul_of_dvd_right hj' _)
      (dvd_mul_of_dvd_left (dvd_pow hd' (by decide : 3 ≠ 0)) _)
  have h₂ : IsCoprime (q:ℤ) 2 := by
    apply hq'.coprime_iff_not_dvd.mpr
    intro ht
    have h : q ∣ 2 := Int.natCast_dvd_natCast.mp ht
    have hh := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
    subst q
    exact hi.odd_det hd' (hn hd') he hj'
  have hb : (q:ℤ) ∣ b := by
    apply hq'.dvd_of_dvd_pow (n:=6)
    apply (show IsCoprime (q:ℤ) (2^2*3^3) from h₂.pow_right.mul_right
      (hi.d3.of_isCoprime_of_dvd_left hd').pow_right).dvd_of_dvd_mul_left
    rw [show (2^2*3^3)*b^6=25*theta b c n-(4*b^3+5*n*c^3)*(23*b^3+40*n*c^3) by
      unfold theta;ring]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_trans hd' he) _) (dvd_mul_of_dvd_left h₀ _)
  apply hq'.not_isUnit
  obtain ⟨e,r,hr,hu,hc,_⟩ := hi.separate hn he
  have h₁ : (q:ℤ) ∣ e*r := hr ▸ dvd_mul_of_dvd_left hb c
  exact h₂.isUnit_of_dvd (dvd_trans
    ((hc.symm.of_isCoprime_of_dvd_left hd').dvd_of_dvd_mul_right h₁) hu)

#print axioms odd_det
#print axioms det_unit

end Seed

end Center

end ThreeCubesResearch.QC
