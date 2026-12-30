import Dec30QCExactUnit

/-! The exact denominator condition for the second output coordinate. -/
namespace ThreeCubesResearch.QC

namespace Center

variable {n p b c d t v w : ℤ}

theorem outer_residue (hn : 2 ∣ d → ¬2 ∣ n)
    (he : d ∣ theta b c n) : outer d ∣ d^3*residueJ n p b c d v := by
  unfold outer
  split
  · rename_i hd
    obtain ⟨z,hz⟩ := even_bc hd (hn hd) he
    obtain ⟨r,rfl⟩ := hd
    unfold residueJ
    rw [hz]
    exact ⟨r^2*(108*z^3*n*(p*(7*b^3+2*n*c^3)-(2*r)^3*v^2)+
      v^3*(32*r^6*v^2-24*r^3*p^2*v+6*p^4)),by ring⟩
  exact dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) (by decide : 3 ≠ 0)) _

namespace Seed

theorem theta_pair (hi : Seed n p b c d t v) (hn : 2 ∣ d → ¬2 ∣ n)
    (he : d ∣ theta b c n) (hw : det3 n p b c d t v*w=target n p b c) :
    outer d ∣ theta b c n ↔ outer d ∣ c^3*Y n p b c t v w := by
  have h₁ := (show IsCoprime (d^4) (p^4) from hi.pd.symm.pow).of_isCoprime_of_dvd_left
    (outer_dvd d)
  have h₂ := (show IsCoprime (d^4) (3^4*det3 n p b c d t v) from
    (hi.d3.pow_right.mul_right (hi.det_unit hn he)).pow_left).of_isCoprime_of_dvd_left
      (outer_dvd d)
  constructor
  · intro ht
    apply h₂.dvd_of_dvd_mul_left
    rw [show (3^4*det3 n p b c d t v)*(c^3*Y n p b c t v w)=
      d^3*residueJ n p b c d v-p^4*theta b c n by linear_combination hi.transfer hw]
    exact dvd_sub (outer_residue hn he) (dvd_mul_of_dvd_right ht _)
  intro ht
  apply h₁.dvd_of_dvd_mul_left
  rw [show p^4*theta b c n=d^3*residueJ n p b c d v-
    (81*det3 n p b c d t v)*(c^3*Y n p b c t v w) by linear_combination hi.transfer hw]
  exact dvd_sub (outer_residue hn he) (dvd_mul_of_dvd_right ht _)

theorem theta_iff (hf : Free n) (hi : Seed n p b c d t v) (hn : 2 ∣ d → ¬2 ∣ n)
    (he : d ∣ theta b c n) (hw : det3 n p b c d t v*w=target n p b c) :
    outer d ∣ theta b c n ↔ d*b^3 ∣ Y n p b c t v w :=
  (hi.theta_pair hn he hw).trans (hi.outer_pair hn he (hi.pair hf hw))

#print axioms outer_residue
#print axioms theta_pair
#print axioms theta_iff

end Seed

end Center

end ThreeCubesResearch.QC
