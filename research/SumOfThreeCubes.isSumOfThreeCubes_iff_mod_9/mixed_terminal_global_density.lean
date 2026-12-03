import MixedSliceHallDescent

/-! Algebraic certificates for the count in `mixed_terminal_global_density.md`. -/
namespace ThreeCubesResearch.MixedTerminalGlobalDensity

open MixedSliceHallDescent

variable {R : Type*} [CommRing R]

def thue (k r m : R) : R := r^3 - 9*k^2*r*m^2 + 4*m^3

theorem coordinates (k u m : R) :
    thue k (2*u+m*k) m = 4*(m^3+(2*u+m*k)*(u-m*k)*(u+2*m*k)) := by
  unfold thue
  ring

theorem rotation (ζ k r m : R) (hζ : ζ^3=1) : thue (ζ*k) (ζ*r) m = thue k r m := by
  unfold thue
  linear_combination (r^3-9*k^2*r*m^2)*hζ

theorem discriminant_identity (t : R) :
    -4*(-18*t^2)^3*2 - 27*2^2 = 108*(432*t^6-1) := by ring

/-- On primitive pairs, the second reduced denominator loses at most a
factor `12 * |64*t^6-1|` from the integral clearing denominator. -/
theorem companion_bezout (a m t : R) :
    (e a m (m*t)+(m^3-8*a^3))*((m*t)^4+(m*t)^2*a^2+a^4)
      - 6*a*(m^3+8*a^3)*t^6*(m^3-8*a^3) = 6*a^7*(64*t^6-1) := by
  unfold e d
  ring

/-- Distinct positive parameters with comparable sizes cannot give
proportional sixth-power discriminants with the reduced denominator bound. -/
theorem discriminant_gap {s t h j : ℤ} (hs : 1≤s) (st : s<t) (ts : t≤s^2)
    (hj : 0<j) (hh : 0<h) (js : j≤3*s) :
    (432*s^6-1)*h^6 ≠ (432*t^6-1)*j^6 := by
  intro eq
  have sp : 0<s := by omega
  have tp : 0<t := by omega
  have jf : 0<j*t := by positivity
  have det : (432*s^6-1)*((h*s)^6-(j*t)^6) = j^6*(t^6-s^6) := by
    linear_combination s^6*eq
  have t6 : s^6<t^6 := by gcongr
  have s6 : (1:ℤ)≤s^6 := one_le_pow₀ hs
  have spos : 0<432*s^6-1 := by linarith
  have dif : 0<(h*s)^6-(j*t)^6 := by
    have pos : 0<j^6*(t^6-s^6) := mul_pos (by positivity) (by linarith)
    rw [← det] at pos
    exact pos_of_mul_pos_right pos spos.le
  have hbig : j*t<h*s := by
    by_contra! hsmall
    have p : (h*s)^6≤(j*t)^6 := by gcongr
    linarith
  have h1 : 1≤h*s-j*t := by omega
  let x := h*s
  let y := j*t
  have px : 0<x := by dsimp [x]; positivity
  have py : 0<y := jf
  have h1' : 1≤x-y := h1
  have leftover : 0≤(x-y)*(x^5+x^4*y+x^3*y^2+x^2*y^3+x*y^4) :=
    mul_nonneg (by omega) (by positivity)
  have lower : y^5≤x^6-y^6 := by
    have p := mul_le_mul_of_nonneg_right h1' (show 0≤y^5 by positivity)
    nlinarith only [p,leftover]
  have lower2 := mul_le_mul_of_nonneg_left lower spos.le
  change (432*s^6-1)*(j*t)^5≤(432*s^6-1)*((h*s)^6-(j*t)^6) at lower2
  rw [det] at lower2
  have le' : (432*s^6-1)*(j*t)^5≤(j*t)*(j*t)^5 := by
    nlinarith only [lower2,show 0≤j^6*s^6 by positivity]
  have le := le_of_mul_le_mul_right le' (show 0<(j*t)^5 by positivity)
  have jts : j*t≤3*s^3 := by
    calc j*t ≤ (3*s)*s^2 := mul_le_mul js ts tp.le (by positivity)
         _ = _ := by ring
  have s3 : (1:ℤ)≤s^3 := one_le_pow₀ hs
  nlinarith [mul_nonneg (show 0≤s^3-1 by omega) (show 0≤s^3 by positivity)]

#print axioms coordinates
#print axioms rotation
#print axioms discriminant_identity
#print axioms companion_bezout
#print axioms discriminant_gap

end ThreeCubesResearch.MixedTerminalGlobalDensity
