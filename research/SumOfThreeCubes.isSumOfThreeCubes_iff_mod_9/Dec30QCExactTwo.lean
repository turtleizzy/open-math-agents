import Dec30QCRatBack

/-! At a primitive level the denominator and the level cannot both be even. -/
namespace ThreeCubesResearch.QC

namespace Center

namespace Data

variable {n p b c d k v w y u : ℤ}

theorem even_level (hi : Data n p b c d k v w y u)
    (hd : 2 ∣ d) (hn : 2 ∣ n) : 8 ∣ n := by
  have hdw : d^2*w ∣ n-u^3 := by
    refine ⟨(d^2*w)^2-3*d^2*w*y+3*y^2,?_⟩
    linear_combination -hi.output
  have hu : 2 ∣ u := by
    apply Int.prime_two.dvd_of_dvd_pow (n:=3)
    apply (dvd_sub_right hn).mp
    exact dvd_trans (dvd_mul_of_dvd_left (dvd_pow hd (by decide : 2 ≠ 0)) _) hdw
  have hc : IsCoprime d (p^2+b*c*k) := by
    obtain ⟨i,j,hij⟩ := (show IsCoprime d (p^2) from hi.pd.symm.pow_right)
    exact ⟨i-j*d^2*v,3*j,by linear_combination hij+j*hi.level⟩
  have hw : 2 ∣ w := by
    apply (hc.of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_left
    rw [show (p^2+b*c*k)*w=n*c^2-b^2*u by linear_combination hi.third]
    exact dvd_sub (dvd_mul_of_dvd_left hn _) (dvd_mul_of_dvd_right hu _)
  apply (dvd_sub_left (show 8 ∣ u^3 from pow_dvd_pow_of_dvd hu 3)).mp
  exact dvd_trans (show 8 ∣ d^2*w from mul_dvd_mul (pow_dvd_pow_of_dvd hd 2) hw) hdw

theorem parity (hf : Free n) (hi : Data n p b c d k v w y u) :
    2 ∣ d → ¬2 ∣ n :=
  fun hd hn => hf 2 Nat.prime_two (hi.even_level hd hn)

#print axioms even_level
#print axioms parity

end Data

end Center

end ThreeCubesResearch.QC
