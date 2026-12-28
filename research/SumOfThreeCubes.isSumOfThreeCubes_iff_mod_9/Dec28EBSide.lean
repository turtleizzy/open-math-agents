import Dec28EBPrime

namespace ThreeCubesResearch.BinaryContact

variable {p q m x y z n : ℤ}

theorem determinant (dl : m∣left4 p q x z) (dr : m∣right4 p q x z) :
    m∣3*p*q*h6 p q*x ∧ m∣3*p*q*h6 p q*z := by
  constructor
  · rw [show 3*p*q*h6 p q*x = p*(4*p^3+q^3)*right4 p q x z -
        4*p*(p^3+q^3)*left4 p q x z by unfold left4 right4 h6;ring]
    exact dvd_sub (dvd_mul_of_dvd_right dr _) (dvd_mul_of_dvd_right dl _)
  rw [show 3*p*q*h6 p q*z = q*(2*p^3-q^3)*right4 p q x z -
      q*(8*p^3-q^3)*left4 p q x z by unfold left4 right4 h6;ring]
  exact dvd_sub (dvd_mul_of_dvd_right dr _) (dvd_mul_of_dvd_right dl _)

theorem coefficient (p q : ℤ) :
    (q*(2*p^3-q^3))^3+(p*(4*p^3+q^3))^3=(p^3+q^3)*(8*p^3-q^3)*h6 p q := by
  unfold h6
  ring

theorem third (hm : Prime m) (s : ¬m∣6) (cp : IsCoprime p q) (d : m∣h6 p q)
    (e : x^3+y^3+z^3=n) (dn : m∣n) (dl : m∣left4 p q x z) : m∣y := by
  let A := q*(2*p^3-q^3)
  let B := p*(4*p^3+q^3)
  have a : ¬m∣A := (axes hm s cp d).2.2
  have c : m∣A^3+B^3 := by
    unfold A B
    rw [coefficient]
    exact dvd_mul_of_dvd_right d _
  have w : m∣(A*x)^3-(B*z)^3 := by
    rw [show (A*x)^3-(B*z)^3=(A*x-B*z)*((A*x)^2+A*x*(B*z)+(B*z)^2) by ring]
    exact dvd_mul_of_dvd_left dl _
  have r : m∣A^3*y^3 := by
    rw [show A^3*y^3=A^3*n-((A*x)^3-(B*z)^3)-(A^3+B^3)*z^3 by rw [←e];ring]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right dn _) w) (dvd_mul_of_dvd_left c _)
  exact hm.dvd_of_dvd_pow (((hm.coprime_iff_not_dvd.mpr a).pow_right).dvd_of_dvd_mul_left r)

theorem first (hm : Prime m) (cp : IsCoprime p q)
    (dp : m∣p) (dl : m∣left4 p q x z) : m∣x := by
  have nz : ¬m∣q := primitive_pair hm cp dp
  have g : m∣q^4*x := by
    rw [show q^4*x=p*(2*q*p^2*x-(4*p^3+q^3)*z)-left4 p q x z by unfold left4;ring]
    exact dvd_sub (dvd_mul_of_dvd_left dp _) dl
  exact (hm.coprime_iff_not_dvd.mpr nz).pow_right.dvd_of_dvd_mul_left g

theorem last (hm : Prime m) (s : ¬m∣6) (cp : IsCoprime p q)
    (dq : m∣q) (dl : m∣left4 p q x z) : m∣z := by
  have nz : ¬m∣p := fun h => primitive_pair hm cp h dq
  have g : m∣4*p^4*z := by
    rw [show 4*p^4*z=q*((2*p^3-q^3)*x-p*q^2*z)-left4 p q x z by unfold left4;ring]
    exact dvd_sub (dvd_mul_of_dvd_left dq _) dl
  have j : ¬m∣4 := fun h => s (hm.dvd_of_dvd_pow (n:=2) (dvd_trans h (by decide)))
  exact ((hm.coprime_iff_not_dvd.mpr j).mul_right
    (hm.coprime_iff_not_dvd.mpr nz).pow_right).dvd_of_dvd_mul_left g

#print axioms determinant
#print axioms first
#print axioms third
#print axioms last

end ThreeCubesResearch.BinaryContact
