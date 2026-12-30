import Dec30QCSingleInput

/-! The extra power of two required when the two denominator factors intersect. -/
namespace ThreeCubesResearch.QC

namespace Center

def modulus (b d : ℤ) := if 2 ∣ b ∧ 2 ∣ d then 8*d else d

theorem mod_fourth (b d : ℤ) : modulus b d ∣ d^4 := by
  unfold modulus
  split
  · rename_i h
    obtain ⟨r,rfl⟩ := h.2
    exact ⟨r^3,by ring⟩
  exact dvd_pow (dvd_refl _) (by decide)

theorem mod_cubic (b d : ℤ) : modulus b d ∣ 4*d^3 := by
  unfold modulus
  split
  · rename_i h
    obtain ⟨r,rfl⟩ := h.2
    exact ⟨2*r^2,by ring⟩
  exact dvd_mul_of_dvd_right (dvd_pow (dvd_refl _) (by decide : 3 ≠ 0)) _

theorem mod_pair (b d : ℤ) : modulus b d ∣ d*b^3 := by
  unfold modulus
  split
  · rename_i h
    obtain ⟨r,rfl⟩ := h.1
    exact ⟨r^3,by ring⟩
  exact dvd_mul_right _ _

namespace Seed

variable {n p b c d t v Y : ℤ}

theorem mod_three (hi : Seed n p b c d t v) : IsCoprime (modulus b d) 9 :=
  (show IsCoprime (d^4) (3^2) from hi.d3.pow).of_isCoprime_of_dvd_left (mod_fourth b d)

theorem mod_unit (hi : Seed n p b c d t v) : IsCoprime (p^3) (modulus b d) :=
  ((show IsCoprime (d^4) (p^3) from hi.pd.symm.pow).of_isCoprime_of_dvd_left
    (mod_fourth b d)).symm

private theorem separate (hi : Seed n p b c d t v) (h : ¬(2 ∣ b ∧ 2 ∣ d)) :
    IsCoprime b d := by
  obtain ⟨u,z,hu⟩ := (show IsCoprime (p^2) d from hi.pd.pow_left)
  have he : (-9*c*t*u)*b+(d^2*v*u+2*z)*d=2 := by
    linear_combination 2*hu-u*hi.level
  by_cases hb : 2 ∣ b
  · obtain ⟨r,m,hm⟩ := Int.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ d from
      fun hd => h ⟨hb,hd⟩)
    exact ⟨r*(-9*c*t*u),r*(d^2*v*u+2*z)+m,by linear_combination r*he+hm⟩
  obtain ⟨r,m,hm⟩ := Int.prime_two.coprime_iff_not_dvd.mpr hb
  exact ⟨r*(-9*c*t*u)+m,r*(d^2*v*u+2*z),by linear_combination r*he+hm⟩

private theorem even (hi : Seed n p b c d t v) {r : ℤ} (hb : b=2*r)
    (hd : 2 ∣ d) : IsCoprime r d := by
  obtain ⟨m,hm⟩ := hd
  obtain ⟨u,z,hu⟩ := (show IsCoprime (p^2) d from hi.pd.pow_left)
  refine ⟨-9*c*t*u,d*m*v*u+z,?_⟩
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  linear_combination 2*hu-u*hi.level+9*c*t*u*hb-d^2*v*u*hm

theorem mod_iff (hi : Seed n p b c d t v) (hb : b^3 ∣ Y) :
    d*b^3 ∣ Y ↔ modulus b d ∣ Y := by
  refine ⟨dvd_trans (mod_pair b d),?_⟩
  unfold modulus
  split
  · rename_i h
    obtain ⟨r,hr⟩ := h.1
    rintro ⟨m,hm⟩
    have ht : r^3 ∣ m := by
      apply (hi.even hr h.2).pow_left.dvd_of_dvd_mul_left
      apply (mul_dvd_mul_iff_left (by decide : (8:ℤ) ≠ 0)).mp
      rw [show 8*r^3=b^3 by rw [hr];ring,← mul_assoc,← hm]
      exact hb
    obtain ⟨a,ha⟩ := ht
    exact ⟨a,by rw [hm,ha,hr];ring⟩
  rename_i h
  exact fun hd => (hi.separate h).symm.pow_right.mul_dvd hd hb

#print axioms mod_three
#print axioms mod_unit
#print axioms mod_iff

end Seed

end Center

end ThreeCubesResearch.QC
