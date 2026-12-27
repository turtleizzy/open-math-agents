import Dec27TripPrimes

/-! The full height bound outside an explicit split-prime case. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

theorem denominator {n : ℤ} {a s w : ℚ}
    (e : 4*((n:ℚ)-a^3)=s*(s^2+3*w^2)) :
    (s*a.den).den ∣ w.den ∧
    ∀ p : ℕ, p.Prime → p∣(s*a.den).den → p%3=1 := by
  have eq : (s*a.den)*((s*a.den)^2+3*(w*a.den)^2)=
      ((4*(n*(a.den:ℤ)^3-a.num^3):ℤ):ℚ) := by
    push_cast
    rw [←Rat.mul_den_eq_num]
    linear_combination -((a.den:ℚ)^3)*e
  have k := rational_sum eq
  exact ⟨k.1.trans (by simpa using Rat.mul_den_dvd w a.den),k.2⟩

variable {n S W : ℤ} {a s w : ℚ} (r : Contact n a s w S W)
include r

theorem Contact.effective (hs : (s*a.den).den=1) :
    ∃ M : ℤ, s*a.den=M ∧
      (a.den:ℤ) ≤ 2519424*n^6 ∧ w.num^2 ≤ 69984*n^5*a.den ∧
      |a.num|^3 ≤ 8*n^2*|w.num|^3 ∧
      (w.den:ℤ) ≤ 16*(a.num^6+(n*(a.den:ℤ)^3)^2) ∧
      |M|^3 ≤ 4*(n*(a.den:ℤ)^3+|a.num|^3) := by
  have h : s*a.den=((s*a.den).num:ℚ) := by
    simpa only [hs,Nat.cast_one,mul_one] using Rat.mul_den_eq_num (s*a.den)
  refine ⟨_,h,?_⟩
  exact r.bounds (by exact_mod_cast a.den_pos) a.isCoprime_num_den
    (by exact_mod_cast w.den_pos) w.isCoprime_num_den
    (by simp) (by simp)
    (by simpa using h)

theorem Contact.dichotomy :
    (s*a.den).den=1 ∨
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ p∣w.den ∧ p∣(s*a.den).den := by
  by_cases he : (s*a.den).den=1
  · exact Or.inl he
  obtain ⟨p,hp,hv⟩ := Nat.exists_prime_and_dvd he
  have b := denominator r.source
  exact Or.inr ⟨p,hp,b.2 p hp hv,hv.trans b.1,hv⟩

#print axioms Contact.effective
#print axioms Contact.dichotomy

end Return
end ThreeCubesResearch.NormPell.Trip
