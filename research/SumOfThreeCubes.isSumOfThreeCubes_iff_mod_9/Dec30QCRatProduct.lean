import Dec30QCRatScale

/-! Two separate divisors of the cleared quadratic input, including primes over two and three. -/
namespace ThreeCubesResearch.QC

namespace Center

private theorem divide_product {a b v H : ℤ} (hb : b ≠ 0) (he : a^2*v=b^2*H)
    (hf : ∀ r : ℕ, r.Prime → (r:ℤ)∣b → ¬(r:ℤ)^3∣v)
    (hh : ∀ r : ℕ, r.Prime → (r:ℤ)∣b → (r:ℤ)∣v → (r:ℤ)∣H) :
    b ∣ a := by
  let t : ℚ := (a:ℚ)/b
  let x := t.num
  let y : ℤ := t.den
  have hc : IsCoprime x y := t.isCoprime_num_den
  have hm : x*b=y*a := by
    have h₀ : (x:ℚ)/(y:ℚ)=(a:ℚ)/b := by
      unfold x y
      push_cast
      exact Rat.num_div_den t
    have hy : (y:ℚ) ≠ 0 := by unfold y;exact_mod_cast t.den_pos.ne'
    have e := (div_eq_div_iff hy (by exact_mod_cast hb : (b:ℚ) ≠ 0)).mp h₀
    rw [mul_comm (a:ℚ)] at e
    exact_mod_cast e
  have ht : x^2*v=y^2*H := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hb)
    calc
      _ = (x*b)^2*v := by ring
      _ = y^2*(a^2*v) := by rw [hm];ring
      _ = _ := by rw [he];ring
  have hy : t.den = 1 := by
    by_contra h₀
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd h₀
    have hd' : (r:ℤ) ∣ y := Int.natCast_dvd_natCast.mpr hd
    have hp' := Nat.prime_iff_prime_int.mp hr
    have hx := hp'.coprime_iff_not_dvd.mpr
      (show ¬(r:ℤ)∣x from fun h₁ => hp'.not_isUnit (hc.isUnit_of_dvd' h₁ hd'))
    have hb' : (r:ℤ) ∣ b := hx.dvd_of_dvd_mul_left (by
      rw [hm];exact dvd_mul_of_dvd_left hd' _)
    have hv : (r:ℤ) ∣ v := hx.pow_right.dvd_of_dvd_mul_left (by
      rw [ht];exact dvd_mul_of_dvd_left (dvd_pow hd' (by decide : 2 ≠ 0)) _)
    apply hf r hr hb'
    apply (show IsCoprime ((r:ℤ)^3) (x^2) from hx.pow).dvd_of_dvd_mul_left
    rw [ht,pow_succ (r:ℤ) 2]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hd' 2) (hh r hr hb' hv)
  rw [show y=1 by unfold y;rw [hy];rfl,one_mul,mul_comm x] at hm
  exact ⟨x,hm.symm⟩

namespace Scale

variable {n p b c d a s y u v w : ℤ}

theorem pair (hi : Scale n p b c d a s y u) (ht : 2*p^2+3*a=d^3*v)
    (hw : s=d^2*w) :
    3*d*b^3*c*y=p*(3*p^2+4*a)*c*w-3*p*n*c^3+a*v := by
  apply mul_left_cancel₀ (pow_ne_zero 3 hi.dp.ne')
  have h := hi.row.pair
  rw [ht,hw] at h
  linear_combination h

theorem product (hi : Scale n p b c d a s y u) (ht : 2*p^2+3*a=d^3*v) :
    a^2*v=b^2*(3*d*b*c*(p^2+a)*y+p*(3*p^2+4*a)*c*u-p*b*a) := by
  apply mul_left_cancel₀ (pow_ne_zero 3 hi.dp.ne')
  have h := identity hi.row
  unfold bracket at h
  linear_combination h-a^2*ht

theorem factor (hf : Free n) (hi : Scale n p b c d a s y u)
    (hv : p*v=b^3-n*c^3) (ht : 2*p^2+3*a=d^3*v) :
    ∃ k : ℤ, a=b*c*k := by
  obtain ⟨w,hw,hu⟩ := hi.square
  have hca : c ∣ a := by
    apply (hi.primal hv).2.symm.dvd_of_dvd_mul_right
    refine ⟨3*d*b^3*y-p*(3*p^2+4*a)*w+3*p*n*c^2,?_⟩
    linear_combination -hi.pair ht hw
  have hba : b ∣ a := by
    apply divide_product hi.bp (hi.product ht)
    · intro r hr hb h₀
      apply hf r hr
      have hc := hi.bc.of_isCoprime_of_dvd_left hb
      apply (show IsCoprime ((r:ℤ)^3) (c^3) from hc.pow).dvd_of_dvd_mul_right
      rw [show n*c^3=b^3-p*v by linear_combination hv]
      exact dvd_sub (pow_dvd_pow_of_dvd hb 3) (dvd_mul_of_dvd_right h₀ _)
    · intro r hr hb h₀
      have hr' := Nat.prime_iff_prime_int.mp hr
      have hc := hi.bc.of_isCoprime_of_dvd_left hb
      have hp := (hi.common hf).symm.of_isCoprime_of_dvd_left hb
      have hn : (r:ℤ) ∣ n := by
        apply (show IsCoprime (r:ℤ) (c^3) from hc.pow_right).dvd_of_dvd_mul_right
        rw [show n*c^3=b^3-p*v by linear_combination hv]
        exact dvd_sub (dvd_pow hb (by decide : 3 ≠ 0)) (dvd_mul_of_dvd_right h₀ _)
      have h₁ : IsCoprime (r:ℤ) (p^2+a) := by
        apply hr'.coprime_iff_not_dvd.mpr
        intro hx
        apply hr'.not_isUnit
        apply (show IsCoprime (r:ℤ) (p^2) from hp.pow_right).isUnit_of_dvd
        rw [show p^2=3*(p^2+a)-d^3*v by linear_combination -ht]
        exact dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right h₀ _)
      have h₂ : (r:ℤ) ∣ w := by
        apply h₁.dvd_of_dvd_mul_left
        rw [show (p^2+a)*w=n*c^2-b^2*u by linear_combination hu]
        exact dvd_sub (dvd_mul_of_dvd_left hn _)
          (dvd_mul_of_dvd_left (dvd_pow hb (by decide : 2 ≠ 0)) _)
      have h₃ : (r:ℤ) ∣ s := by rw [hw];exact dvd_mul_of_dvd_right h₂ _
      have h₄ : (r:ℤ) ∣ u := by
        apply hr'.dvd_of_dvd_pow (n:=3)
        rw [show u^3=n-s*(s^2-3*s*y+3*y^2) by linear_combination -hi.output]
        exact dvd_sub hn (dvd_mul_of_dvd_left h₃ _)
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _) _) _)
        (dvd_mul_of_dvd_right h₄ _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)
  exact hi.bc.mul_dvd hba hca

#print axioms product
#print axioms factor

end Scale

end Center

end ThreeCubesResearch.QC
