import FiberRatioTangentContraction

/-! Arithmetic restrictions on the final step into a bounded common denominator. -/

namespace ThreeCubesResearch.FiberRatioTangentContraction

/-- A polynomial Bézout identity bounds the possible final divisor, including
when the two terms have common prime factors. -/
theorem last_resultant {A m u : ℤ}
    (h : (A-2*m*u^3)∣u*(2*A-m*u^3)) : (A-2*m*u^3)∣3*A^2 := by
  obtain ⟨k,hk⟩ := h
  exact ⟨3*(A+2*m*u^3)+4*m*u^2*(k-2*u),by linear_combination 4*m*u^2*hk⟩

/-- Scaling the output by its denominator D scales the target to p D³.
When p is prime to the scaled old coordinate, the unsigned final divisor is
at most 3 D⁶, uniformly in p. -/
theorem last_prime_unit {p D a : ℤ} (hp : Prime p) (odd : ¬p∣2) (unit : ¬p∣a)
    (h : (p*D^3-2*a^3)∣a*(2*(p*D^3)-a^3)) : (p*D^3-2*a^3)∣3*D^6 := by
  have hf : ¬p∣p*D^3-2*a^3 := by
    intro hf
    have h₂ : p∣2*a^3 := by
      obtain ⟨l,hl⟩ := hf
      exact ⟨D^3-l,by linear_combination -hl⟩
    exact (hp.dvd_mul.mp h₂).elim odd (fun e => unit (hp.dvd_of_dvd_pow e))
  have hr := last_resultant (A:=p*D^3) (m:=1) (u:=a) (by simpa using h)
  have both : (p*D^3-2*a^3)∣(3*D^6)*p^2 := by
    convert hr using 1 <;> ring
  exact (((hp.coprime_iff_not_dvd.mpr hf).symm).pow_right (n:=2)).dvd_of_dvd_mul_right both

/-- When the distinguished coordinate is p*u and p does not divide the chosen
output denominator D, the remaining quadratic dependence on p is bounded. -/
theorem last_prime_multiple {p D u : ℤ} (hp : Prime p) (unit : ¬p∣D)
    (h : (p*D^3-2*(p*u)^3)∣(p*u)*(2*(p*D^3)-(p*u)^3)) :
    (D^3-2*p^2*u^3)∣3*D^6 := by
  have hf : ¬p∣D^3-2*p^2*u^3 := by
    intro hf
    obtain ⟨l,hl⟩ := hf
    have hd : p∣D^3 := ⟨l+2*p*u^3,by linear_combination hl⟩
    exact unit (hp.dvd_of_dvd_pow hd)
  obtain ⟨k,hk⟩ := h
  have hpdiv : (D^3-2*p^2*u^3)∣(u*(2*D^3-p^2*u^3))*p := by
    refine ⟨k,?_⟩
    apply mul_left_cancel₀ hp.ne_zero (b:=_)
    linear_combination hk
  have hd := ((hp.coprime_iff_not_dvd.mpr hf).symm).dvd_of_dvd_mul_right hpdiv
  convert last_resultant (m:=p^2) hd using 1 <;> ring

/-- A coordinate denominator in the final output forces the same denominator to
clear the old distinguished coordinate. This is the scaling identity which
connects the two divisibility statements above to an arbitrary bounded output. -/
theorem next_scale (n c D : ℚ) (hD : D ≠ 0) :
    next (n*D^3) (D*c) = D*(next n c) := by
  dsimp only [next]
  by_cases h : n-2*c^3=0
  · have hs : n*D^3-2*(D*c)^3=0 := by linear_combination D^3*h
    simp [hs,h]
  · have hs : n*D^3-2*(D*c)^3≠0 := by
      convert mul_ne_zero (pow_ne_zero 3 hD) h using 1
      ring
    field_simp

/-- Primitive normalization at a unit boundary prime preserves every denominator
prime-power exponent. The hypotheses say that both raw normalization factors
are units at that prime. -/
theorem denominator_power_iff {p q d D E : ℤ} (eqn : q*D=d*E) (hq : IsCoprime p q)
    (hE : IsCoprime p E) (l : ℕ) : p^l∣D ↔ p^l∣d := by
  constructor
  · intro h
    apply (hE.pow_left (m:=l)).dvd_of_dvd_mul_right
    rw [←eqn]
    exact dvd_mul_of_dvd_right h _
  · intro h
    apply (hq.pow_left (m:=l)).dvd_of_dvd_mul_left
    rw [eqn]
    exact dvd_mul_of_dvd_left h _

#print axioms last_resultant
#print axioms last_prime_unit
#print axioms last_prime_multiple
#print axioms next_scale
#print axioms denominator_power_iff

end ThreeCubesResearch.FiberRatioTangentContraction
