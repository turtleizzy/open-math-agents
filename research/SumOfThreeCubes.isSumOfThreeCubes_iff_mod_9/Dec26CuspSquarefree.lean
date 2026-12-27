import Dec26CuspPrime

/-! At squarefree discriminant parameter a primitive coordinate is automatic. -/
namespace ThreeCubesResearch.CuspIndex

variable {s F z d : ℤ}

theorem primitive_of_squarefree (hsf : Squarefree F) (hc : IsCoprime F (6*s))
    (he : F+3*s*d^2+4*z^3=0) : IsCoprime F (2*z) := by
  rw [show 6*s=2*(3*s) by ring] at hc
  apply hc.of_mul_right_left.mul_right
  by_contra bad
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd
    (mt Int.isCoprime_iff_gcd_eq_one.mpr bad)
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hg : (p:ℤ) ∣ (F.gcd z:ℤ) := by exact_mod_cast hd
  have hf := hg.trans (Int.gcd_dvd_left _ _)
  have hz := hg.trans (Int.gcd_dvd_right _ _)
  have hv : (p:ℤ) ∣ 3*s*d^2 := by
    rw [show 3*s*d^2= -(F+4*z^3) by linear_combination he]
    exact dvd_neg.mpr (dvd_add hf (dvd_mul_of_dvd_right (dvd_pow hz (by decide : (3:ℕ)≠0)) _))
  have hns : ¬(p:ℤ) ∣ 3*s := fun ha =>
    hpr.not_isUnit (hc.of_mul_right_right.isUnit_of_dvd' hf ha)
  obtain ⟨a,ha⟩ := hpr.dvd_of_dvd_pow ((hpr.dvd_mul.mp hv).resolve_left hns)
  obtain ⟨b,hb⟩ := hz
  rw [ha,hb] at he
  apply hpr.not_isUnit
  exact hsf _ ⟨-(3*s*a^2+4*p*b^3),by linear_combination he⟩

theorem squarefree_iff (n s : ℤ) (hsf : Squarefree (s^3-4*n))
    (hc : IsCoprime (s^3-4*n) (6*s)) :
    (∃ v k w : ℤ, cubicValue s (s^3-4*n) v k w= -1) ↔
      ∃ x y z : ℤ, x+y=s ∧ n=x^3+y^3+z^3 := by
  rw [value_iff]
  constructor
  · rintro ⟨x,y,z,a,b,_⟩
    exact ⟨x,y,z,a,b⟩
  rintro ⟨x,y,z,rfl,b⟩
  exact ⟨x,y,z,rfl,b,primitive_of_squarefree (d:=x-y) hsf hc
    (by linear_combination -4*b)⟩

#print axioms primitive_of_squarefree
#print axioms squarefree_iff

end ThreeCubesResearch.CuspIndex
