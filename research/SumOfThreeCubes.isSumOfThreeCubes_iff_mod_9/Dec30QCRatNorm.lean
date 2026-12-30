import Dec30QCRatLocal

/-! The extra denominator divides a positive definite binary quadratic, with no exception at two. -/
namespace ThreeCubesResearch.QC

namespace Center

def quad (b X : ℤ) := 2*b^2-b*X+2*X^2

namespace Data

variable {n p b c d k v w y u : ℤ}

theorem first_quad (hi : Data n p b c d k v w y u) (hs : d^2 ∣ n-u^3) :
    d ∣ (b+2*c*u)*quad b (c*u) := by
  have hu : d ∣ n-u^3 := dvd_trans (dvd_pow (dvd_refl d) (by decide : 2 ≠ 0)) hs
  rw [show (b+2*c*u)*quad b (c*u)=2*b^3+4*n*c^3+3*b^2*c*u-(n-u^3)*(4*c^3) by
    unfold quad;ring]
  exact dvd_sub hi.first (dvd_mul_of_dvd_left hu _)

theorem second_quad (hi : Data n p b c d k v w y u) (hs : d^2 ∣ n-u^3) :
    d^2 ∣ quad b (c*u)^2*(c*u*(b+c*u)) := by
  have h := (show IsCoprime (d^3) 3 from
    (Int.prime_three.coprime_iff_not_dvd.mpr hi.d3).symm.pow_left).dvd_of_dvd_mul_left
      hi.second_strong
  have ht : d^2 ∣ d^3 := ⟨d,by ring⟩
  rw [show quad b (c*u)^2*(c*u*(b+c*u)) =
    (5*b^3+4*n*c^3)*(n*c^3)+(4*b^3+5*n*c^3)*(b^2*c*u)-
    (n-u^3)*(c^3*(5*b^3+4*(n*c^3+(c*u)^3)+5*b^2*c*u)) by unfold quad;ring]
  exact dvd_sub (dvd_trans ht h) (dvd_mul_of_dvd_left hs _)

theorem signed_quad (hi : Data n p b c d k v w y u) (hs : d^2 ∣ n-u^3) :
    d ∣ quad b (c*u)*b := by
  apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
  rw [show (quad b (c*u)*b)^2=((b+2*c*u)*quad b (c*u))^2-
      4*(quad b (c*u)^2*(c*u*(b+c*u))) by ring]
  exact dvd_sub (pow_dvd_pow_of_dvd (hi.first_quad hs) 2) (dvd_mul_of_dvd_right
    (hi.second_quad hs) _)

private theorem cancel_pair (hi : Data n p b c d k v w y u) (hs : d^2 ∣ n-u^3)
    {r : ℕ} (hr : r.Prime) (he : (r:ℤ)^2 ∣ d) (hb : (r:ℤ) ∣ b)
    (h₀ : (r:ℤ) ∣ c*u*(b+c*u)) : (r:ℤ)^3 ∣ n := by
  have hu : (r:ℤ) ∣ u := by
    apply (hi.bc.of_isCoprime_of_dvd_left hb).dvd_of_dvd_mul_left
    apply (Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow (n:=2)
    rw [show (c*u)^2=c*u*(b+c*u)-b*(c*u) by ring]
    exact dvd_sub h₀ (dvd_mul_of_dvd_left hb _)
  have hd : (r:ℤ)^3 ∣ d^2 :=
    dvd_trans (show (r:ℤ)^3 ∣ ((r:ℤ)^2)^2 from ⟨r,by ring⟩) (pow_dvd_pow_of_dvd he 2)
  exact (dvd_sub_left (pow_dvd_pow_of_dvd hu 3)).mp (dvd_trans hd hs)

set_option maxHeartbeats 420000

theorem norm (hf : Free n) (hi : Data n p b c d k v w y u) (hs : d^2 ∣ n-u^3) :
    d ∣ quad b (c*u) := by
  let q := quad b (c*u)
  let t : ℚ := (q:ℚ)/d
  let a := t.num
  let e : ℤ := t.den
  have hc : IsCoprime a e := t.isCoprime_num_den
  have hm : a*d=e*q := by
    have h₀ : (a:ℚ)/(e:ℚ)=(q:ℚ)/d := by
      unfold a e
      push_cast
      exact Rat.num_div_den t
    have hy : (e:ℚ) ≠ 0 := by unfold e;exact_mod_cast t.den_pos.ne'
    have hx : (d:ℚ) ≠ 0 := by exact_mod_cast hi.dp.ne'
    have h := (div_eq_div_iff hy hx).mp h₀
    rw [mul_comm (q:ℚ)] at h
    exact_mod_cast h
  have hb : e ∣ b := by
    obtain ⟨m,hh⟩ := hi.signed_quad hs
    change q*b=d*m at hh
    apply hc.symm.dvd_of_dvd_mul_left
    refine ⟨m,?_⟩
    apply mul_left_cancel₀ hi.dp.ne'
    linear_combination b*hm+e*hh
  have hs' : e ∣ c*u*(b+c*u) := by
    obtain ⟨m,hh⟩ := hi.second_quad hs
    change q^2*(c*u*(b+c*u))=d^2*m at hh
    apply (show IsCoprime e (a^2) from hc.symm.pow_right).dvd_of_dvd_mul_left
    refine ⟨e*m,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hi.dp.ne')
    linear_combination (a*d+e*q)*(c*u*(b+c*u))*hm+e^2*hh
  have hy : t.den = 1 := by
    by_contra h₀
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd h₀
    have he : (r:ℤ) ∣ e := Int.natCast_dvd_natCast.mpr hd
    have hb' := dvd_trans he hb
    have h₁ := dvd_trans he hs'
    have hq : (r:ℤ) ∣ q := by
      rw [show q=2*(c*u*(b+c*u))+b*(2*b-3*c*u) by unfold q quad;ring]
      exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_left hb' _)
    have hd' : (r:ℤ)^2 ∣ d := by
      apply (hc.symm.of_isCoprime_of_dvd_left he).pow_left.dvd_of_dvd_mul_left
      rw [hm,sq]
      exact mul_dvd_mul he hq
    exact hf r hr (hi.cancel_pair hs hr hd' hb' h₁)
  rw [show e=1 by unfold e;rw [hy];rfl,one_mul,mul_comm a] at hm
  exact ⟨a,hm.symm⟩

#print axioms first_quad
#print axioms second_quad
#print axioms signed_quad
#print axioms norm

end Data

end Center

end ThreeCubesResearch.QC
