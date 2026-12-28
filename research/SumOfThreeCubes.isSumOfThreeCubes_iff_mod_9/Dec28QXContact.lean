import Mathlib

namespace ThreeCubesResearch.QXContact

theorem mixed (a b c d k l q u : ℚ)
    (ha : 3*a = (k+1)*q-k)
    (hb : b = (k+1)*q*u)
    (hc : c = (k+1)*q*u^2)
    (hd : 3*d = (k+1)*q*u^3-k)
    (h1 : 3*(2*a*b+c^2)+3*k*q*u = 3*l*q*u)
    (h2 : 3*(b^2+2*c*d)+3*k*q*u^2 = 3*l*q*u^2) :
    (k+1)^2*q^2*u^2*(u^3-1) = 0 := by
  rw [hb, hc] at h1 h2
  linear_combination u*h1 - h2 - (2*(k+1)*q*u^2)*ha + (2*(k+1)*q*u^2)*hd

theorem obstruction (a b c d k l q u : ℚ) (hu : u ≠ 0) (hq : q ≠ 0)
    (ha : 3*a = (k+1)*q-k)
    (hb : b = (k+1)*q*u)
    (hc : c = (k+1)*q*u^2)
    (hd : 3*d = (k+1)*q*u^3-k)
    (h0 : 3*a^2+k*q = l*(q-1))
    (h1 : 3*(2*a*b+c^2)+3*k*q*u = 3*l*q*u)
    (h2 : 3*(b^2+2*c*d)+3*k*q*u^2 = 3*l*q*u^2) :
    u = 1 := by
  have he := mixed a b c d k l q u ha hb hc hd h1 h2
  by_cases hk : k+1 = 0
  · rw [hk] at ha hb hc
    have ha' : a = 1/3 := by linarith
    rw [hb,hc] at h1
    have hl : (k-l)*q*u = 0 := by linear_combination h1 / 3
    have hkl := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hl).resolve_right hu)).resolve_right hq)
    rw [ha', ← hkl] at h0
    linarith
  · have h := (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ hq)) (pow_ne_zero _ hu))
    have hp : 0 < u^2+u+1 := by nlinarith [sq_nonneg (2*u+1)]
    have h' : (u-1)*(u^2+u+1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hp.ne')

theorem local_example {R : Type*} [CommRing R] [CharP R 3] (t : R) :
    (t^3*(t^4-1))^2*(t^4-1) = (t^6)^3-t^6 := by
  have h3 : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
  linear_combination (t^10-t^14)*h3

#print axioms obstruction
#print axioms local_example

end ThreeCubesResearch.QXContact
