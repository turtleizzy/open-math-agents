import Dec27IDDivisor

/-! When the third summand is negative, factors within a ratio of two
give a window of width less than the cubic congruence modulus. -/
namespace ThreeCubesResearch.ID.Divisor

variable {n s u d l : ℤ}

theorem R_pos (hs : 0 < s) (hu : 0 < u) : 0 < R s (-u) := by
  rw [show R s (-u) = s^3+4*s^2*u+6*s*u^2+6*u^3 by unfold R; ring]
  positivity

private theorem lower (hs : 0 < s) (hu : 0 < u) (hn : 4*n ≤ s^3)
    (hp : 3*d*l = (Q s (-u))^3-n*s^3) :
    (R s (-u)-s^3)^2 < 4*d*l := by
  have h : 0 < s^3*(3*s^3+24*s^2*u+36*s*u^2+32*u^3) := by positivity
  have he : 3*(4*d*l-(R s (-u)-s^3)^2) =
      s^3*(3*s^3+24*s^2*u+36*s*u^2+32*u^3)+s^3*(s^3-4*n) := by
    unfold R
    unfold Q at hp
    linear_combination 4*hp
  have h' := mul_nonneg (show 0 ≤ s^3 by positivity) (sub_nonneg.mpr hn)
  linarith only [he,h,h']

private theorem upper (hu : 0 < u) (hus : u < s) (hn : -s^2 ≤ n)
    (hp : 3*d*l = (Q s (-u))^3-n*s^3) :
    9*d*l < 2*(R s (-u)+s^3)^2 := by
  have hs := hu.trans hus
  let A := 9*u^5+27*s*u^4+48*s^2*u^3+36*s^3*u^2+19*s^4*u
  have ha : 0 < (s-u)*A := by
    unfold A
    have : 0 < s-u := by omega
    positivity
  have hb := mul_nonneg (show 0 ≤ s^5 by positivity) (show 0 ≤ 5*(s-u)-3 by omega)
  have hc := mul_nonneg (show 0 ≤ 3*s^3 by positivity) (show 0 ≤ n+s^2 by omega)
  have he : 2*(R s (-u)+s^3)^2-9*d*l =
      (s-u)*A+s^5*(5*(s-u)-3)+3*s^3*(n+s^2) := by
    unfold R A
    unfold Q at hp
    linear_combination -3*hp
  linarith only [he,ha,hb,hc]

theorem window (hu : 0 < u) (hus : u < s) (hlo : -s^2 ≤ n) (hhi : 4*n ≤ s^3)
    (hp : 3*d*l = (Q s (-u))^3-n*s^3)
    (hd : 0 < d) (hl : 0 < l) (hd' : d ≤ 2*l) (hl' : l ≤ 2*d) :
    |R s (-u) - (d+l)| < s^3 := by
  have hs := hu.trans hus
  have ha := lower hs hu hhi hp
  have hb := upper hu hus hlo hp
  have hc := mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hl')
  have ht := R_pos hs hu
  rw [abs_lt]
  constructor
  · by_contra! h
    have hx := mul_nonneg (show 0 ≤ d+l-(R s (-u)+s^3) by linarith only [h])
      (show 0 ≤ d+l+(R s (-u)+s^3) by positivity)
    linarith only [hx,hb,hc]
  · by_contra! h
    have hx := mul_nonneg (show 0 ≤ R s (-u)-s^3-(d+l) by linarith only [h])
      (show 0 ≤ R s (-u)-s^3+(d+l) by linarith only [h,hd,hl])
    linarith only [hx,ha,sq_nonneg (d-l)]

theorem balanced (hs : 0 < s) (hu : 0 < u) (hn : 4*n ≤ s^3)
    (hp : 3*d*l = (Q s (-u))^3-n*s^3) (hr : d+l = R s (-u)) :
    0 < d ∧ 0 < l ∧ d < 2*l ∧ l < 2*d := by
  have ha : 0 < (R s (-u))^2 - 12*s^3*u^3 := by
    rw [show (R s (-u))^2 - 12*s^3*u^3 =
      (4*s^2*u+6*s*u^2)^2 + s^6 + 36*u^6 +
      2*(s^3+6*u^3)*(4*s^2*u+6*s*u^2) by unfold R; ring]
    positivity
  have hb := mul_nonneg (show 0 ≤ 3*s^3 by positivity) (sub_nonneg.mpr hn)
  have he : 4*(9*d*l-2*(R s (-u))^2) =
      (R s (-u))^2-12*s^3*u^3 + 3*s^3*(s^3-4*n) := by
    unfold R
    unfold Q at hp
    linear_combination 12*hp
  have h : 2*(d+l)^2 < 9*d*l := by rw [hr]; linarith only [ha,hb,he]
  have hc := R_pos hs hu
  have hd : d < 2*l := by
    by_contra! H
    have hh := mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ 2*d-l by linarith only [H,hr,hc])
    linarith only [hh,h]
  have hl : l < 2*d := by
    by_contra! H
    have hh := mul_nonneg (sub_nonneg.mpr H) (sub_nonneg.mpr hd.le)
    linarith only [hh,h]
  exact ⟨by linarith only [hl,hr,hc],by linarith only [hd,hr,hc],hd,hl⟩

#print axioms R_pos
#print axioms window
#print axioms balanced

end ThreeCubesResearch.ID.Divisor
