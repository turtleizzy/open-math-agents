import Dec30QCExactIdentity

/-! The sharpened sextic modulus and the common factor of the input product and the denominator. -/
namespace ThreeCubesResearch.QC

namespace Center

def outer (d : ℤ) := if 2 ∣ d then 8*d else d

theorem outer_dvd (d : ℤ) : outer d ∣ d^4 := by
  unfold outer
  split
  · rename_i h
    obtain ⟨r,rfl⟩ := h
    exact ⟨r^3,by ring⟩
  exact dvd_pow (dvd_refl _) (by decide)

theorem dvd_outer (d : ℤ) : d ∣ outer d := by
  unfold outer
  split
  · exact dvd_mul_left _ _
  exact dvd_refl _

theorem even_bc {n b c d : ℤ} (hd : 2 ∣ d) (hn : ¬2 ∣ n)
    (he : d ∣ theta b c n) : 2 ∣ b*c := by
  apply Int.prime_two.dvd_of_dvd_pow (n:=3)
  apply (show IsCoprime (2:ℤ) (11*n) from
    (Int.prime_two.coprime_iff_not_dvd.mpr (by decide)).mul_right
      (Int.prime_two.coprime_iff_not_dvd.mpr hn)).dvd_of_dvd_mul_left
  rw [show (11*n)*(b*c)^3=theta b c n-2*(4*b^6+4*n^2*c^6) by unfold theta;ring]
  exact dvd_sub (dvd_trans hd he) (dvd_mul_right _ _)

namespace Seed

variable {n p b c d t v : ℤ}

theorem half (hi : Seed n p b c d t v) {r : ℤ} (hr : b*c=2*r) (hd : 2 ∣ d) :
    IsCoprime (r*t) d := by
  obtain ⟨m,hm⟩ := hd
  obtain ⟨u,z,hu⟩ := (show IsCoprime (p^2) d from hi.pd.pow_left)
  refine ⟨-9*u,d*m*v*u+z,?_⟩
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  linear_combination 2*hu-u*hi.level+9*t*u*hr-d^2*v*u*hm

theorem separate (hi : Seed n p b c d t v) (hn : 2 ∣ d → ¬2 ∣ n)
    (he : d ∣ theta b c n) :
    ∃ e r : ℤ, b*c=e*r ∧ e ∣ 2 ∧ IsCoprime r d ∧ outer d=e^3*d := by
  by_cases hd : 2 ∣ d
  · obtain ⟨r,hr⟩ := even_bc hd (hn hd) he
    exact ⟨2,r,hr,dvd_refl _,(hi.half hr hd).of_mul_left_left,by simp [outer,hd]⟩
  refine ⟨1,b*c,by ring,one_dvd _,?_,by simp [outer,hd]⟩
  obtain ⟨u,z,hu⟩ := (show IsCoprime (p^2) d from hi.pd.pow_left)
  obtain ⟨a,m,hm⟩ := Int.prime_two.coprime_iff_not_dvd.mpr hd
  exact ⟨-9*t*u*a,(d^2*v*u+2*z)*a+m,by linear_combination hm+2*a*hu-a*u*hi.level⟩

theorem outer_pair (hi : Seed n p b c d t v) (hn : 2 ∣ d → ¬2 ∣ n)
    (he : d ∣ theta b c n) {A : ℤ} (hb : b^3 ∣ A) :
    outer d ∣ c^3*A ↔ d*b^3 ∣ A := by
  obtain ⟨e,r,hr,hu,hc,hm⟩ := hi.separate hn he
  have he' : e ≠ 0 := by intro h;rw [h] at hu;norm_num at hu
  obtain ⟨a,rfl⟩ := hb
  rw [mul_comm d,hm,← mul_assoc,mul_comm (c^3),← mul_pow,hr,mul_pow,mul_assoc,
    mul_dvd_mul_iff_left (pow_ne_zero 3 he'),mul_dvd_mul_iff_left (pow_ne_zero 3 hi.bp)]
  exact ⟨hc.symm.pow_right.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

#print axioms outer_dvd
#print axioms dvd_outer
#print axioms even_bc
#print axioms half
#print axioms separate
#print axioms outer_pair

end Seed

end Center

end ThreeCubesResearch.QC
