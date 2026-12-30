import Dec30QCFormula
import Dec26RationalReciprocity

/-! At three the two candidate lowest terms of a scaled polynomial differ
in their orders modulo nine. A common divisor comparison avoids valuation lemmas. -/
namespace ThreeCubesResearch.QC

variable {a b u v : ℤ} {m : ℕ}

theorem unit_mul (ha : ¬3∣a) (hb : ¬3∣b) : ¬3∣a*b :=
  mt Int.prime_three.dvd_or_dvd (not_or.mpr ⟨ha,hb⟩)

theorem unit_pow (e : ℕ) (ha : ¬3∣a) : ¬3∣a^e :=
  mt Int.prime_three.dvd_of_dvd_pow ha

theorem cancel_unit (hu : ¬3∣u) (h : 3^m∣u*v) : 3^m∣v :=
  (Int.prime_three.coprime_iff_not_dvd.mpr hu).pow_left.dvd_of_dvd_mul_left h

theorem cancel_partial {p q v : ℤ} (hp : p≠0)
    (h : p*q ∣ u*(p*v)) : q ∣ u*v := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_⟩
  apply mul_left_cancel₀ hp
  linear_combination hz

private theorem deep_poly {p q l e f g t s d k : ℤ}
    (hs : 3∣s) (hk : ¬3∣k) (hg : ¬3∣g)
    (hd : 3 ∣ t → ¬3∣d) (hl : ¬3∣t → ¬3∣l)
    (hv : 3^6 ∣ (p*s^6 + q*(3*k)*s^3 + l*(3*k)^2)*t^9 +
      e*d^3*(3*k)^3*t^6 + f*d^6*(3*k)^4*t^3 + g*d^9*(3*k)^5) :
    False := by
  by_cases ht : 3∣t
  · have hu := unit_mul (unit_mul hg (unit_pow 9 (hd ht))) (unit_pow 5 hk)
    obtain ⟨T,rfl⟩ := ht
    have he : (p*s^6 + q*(3*k)*s^3 + l*(3*k)^2)*(3*T)^9 +
        e*d^3*(3*k)^3*(3*T)^6 + f*d^6*(3*k)^4*(3*T)^3 + g*d^9*(3*k)^5 =
        243*(g*d^9*k^5) + 729*((p*s^6 + q*(3*k)*s^3 + l*(3*k)^2)*27*T^9 +
          27*e*d^3*k^3*T^6 + 3*f*d^6*k^4*T^3) := by ring
    rw [he] at hv
    omega
  · have hu := unit_mul (unit_mul (hl ht) (unit_pow 2 hk)) (unit_pow 9 ht)
    obtain ⟨S,rfl⟩ := hs
    have he : (p*(3*S)^6 + q*(3*k)*(3*S)^3 + l*(3*k)^2)*t^9 +
        e*d^3*(3*k)^3*t^6 + f*d^6*(3*k)^4*t^3 + g*d^9*(3*k)^5 =
        9*(l*k^2*t^9) + 27*((27*p*S^6+3*q*k*S^3)*t^9 + e*d^3*k^3*t^6 +
          3*f*d^6*k^4*t^3 + 9*g*d^9*k^5) := by ring
    rw [he] at hv
    omega

theorem scale_unit {p q l e f g z k s : ℤ}
    (sn : s≠0) (hk : 3 ∣ s → ¬3∣k) (hg : ¬3∣g)
    (hl : 3∣z → ¬3∣l) (hu : ¬3∣u)
    (hv : 3^6*s^9 ∣ u*poly p q l e f g z (3*k) s) :
    ¬3∣s := by
  intro hs
  obtain ⟨b,t,d,hbs,hbd,co⟩ := TripleReciprocity.remove_gcd sn z
  have bn : b≠0 := by
    intro h
    exact sn (by rw [hbs,h,zero_mul])
  apply deep_poly (p:=p) (q:=q) (l:=l) (e:=e) (f:=f) (d:=d) (t:=t) hs (hk hs) hg
  · intro ht hit
    exact (Int.prime_three.coprime_iff_not_dvd.mp (co.of_isCoprime_of_dvd_left ht)) hit
  · intro ht
    apply hl
    rw [hbd]
    exact dvd_mul_of_dvd_left ((Int.prime_three.dvd_or_dvd (hbs ▸ hs)).resolve_right ht) _
  · apply cancel_unit hu
    obtain ⟨j,hj⟩ := hv
    refine ⟨t^9*j,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 9 bn)
    unfold poly at hj
    rw [hbs,hbd] at hj
    rw [hbs]
    linear_combination hj

#print axioms scale_unit

end ThreeCubesResearch.QC
