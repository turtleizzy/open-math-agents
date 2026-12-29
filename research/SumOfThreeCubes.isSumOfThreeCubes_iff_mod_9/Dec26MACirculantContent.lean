import Dec26MACirculantReturn

/-! Normalize the two incidences at an integer input. The square of an
explicit divisor must divide the level times the cube of the normal. -/
namespace ThreeCubesResearch.Circulant

variable {a e s t r Z n j : ℤ}

theorem hesse_level (hn : N a e s=t^3) (hz : right a e s t r=J a e s*Z) :
    J a e s^3+(t*r-D a e s)^3+3*Z*t*J a e s*(t*r-D a e s)=
      level a e t r*t^3 := by
  unfold level D J
  unfold right D J at hz
  unfold N at hn ⊢
  linear_combination (s^3-a^3+t^3)*hn - 3*t*(t*r-(a^2-e*s))*hz

theorem content_left (hl : J a e s∣left a e s t r) :
    J a e s∣a*(t*r-D a e s) := by
  rw [show a*(t*r-D a e s)=s*J a e s-left a e s t r by unfold left;ring]
  exact dvd_sub (dvd_mul_left _ _) hl

theorem content_mid (hm : J a e s∣mid a e s t r) :
    J a e s∣s*(t*r-D a e s) := by
  rw [show s*(t*r-D a e s)=mid a e s t r+e*J a e s by unfold mid J D E;ring]
  exact dvd_add hm (dvd_mul_left _ _)

theorem norm_square (hn : N a e s=t^3) (he : level a e t r=n)
    (hz : right a e s t r=J a e s*Z)
    (hj : j∣J a e s) (hq : j∣t*r-D a e s) : j^2∣n*t^3 := by
  rw [←he,←hesse_level hn hz]
  have cube (x : ℤ) (h : j∣x) : j^2∣x^3 :=
    (pow_dvd_pow_of_dvd h 2).trans (pow_dvd_pow _ (by decide : 2≤3))
  refine dvd_add (dvd_add (cube _ hj) (cube _ hq)) ?_
  rw [sq,mul_assoc]
  exact dvd_mul_of_dvd_right (mul_dvd_mul hj hq) _

theorem square_test (hn : N a e s=t^3) (he : level a e t r=n)
    (hl : J a e s∣left a e s t r) (hm : J a e s∣mid a e s t r)
    (hr : J a e s∣right a e s t r)
    (hj : J a e s=(a.gcd s:ℤ)*j) (hg : (a.gcd s:ℤ)≠0) :
    j^2∣n*t^3 := by
  obtain ⟨Z,hz⟩ := hr
  apply norm_square hn he hz (by rw [hj];exact dvd_mul_left _ _)
  apply Int.dvd_of_mul_dvd_mul_left hg
  rw [←hj]
  obtain ⟨u,hu⟩ := content_left hl
  obtain ⟨v,hv⟩ := content_mid hm
  rw [Int.gcd_eq_gcd_ab]
  exact ⟨u*a.gcdA s+v*a.gcdB s,by linear_combination a.gcdA s*hu+a.gcdB s*hv⟩

#print axioms hesse_level
#print axioms content_left
#print axioms content_mid
#print axioms norm_square
#print axioms square_test
end ThreeCubesResearch.Circulant
