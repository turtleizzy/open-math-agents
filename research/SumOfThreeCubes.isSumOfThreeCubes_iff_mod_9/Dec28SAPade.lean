import Dec28SACancel

/-! Exact Padé remainder, coefficients of the second cancellation, and the exceptional line. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

variable {K : Type*} [Field K]

def Z (x : K) := q x/(L x*c x)
def padeB (x : K) := 13063 + 258778*x - 581081*x^2
def padeA (x : K) := (-65315 + 2311498*x + 23500000*x^2)/48
def P₀ (x : K) := 4*g₀ x/(3*p x ^ 2)*(L x*c x)^2
def corr (x : K) := gamma x + 2*f x/c x - 2*q x/p x - 1/(3*p x ^ 2)
def P₁ (x : K) := P₀ x*corr x

/-- The main term of `s^3/k^3` on the exceptional line. -/
def exceptional (x : K) := -4*g₀ x/(3*p x ^ 2*H₀ x*q x)
def tail (x : K) :=
  4544384*x^5 - 20350208*x^4 + 18811344*x^3 +
    21904126*x^2 - 39649747*x + 15560226

variable [CharZero K] {x : K}

theorem Good.Lc_eq (hx : Good x) :
    L x*c x = 16*b x ^ 2*h x/(9*a x*u x ^ 2*v x) := by
  have ha := hx.ha
  unfold L c
  field_simp [ha,hx.hu,hx.hv]
  ring

theorem Good.Z_eq (hx : Good x) :
    Z x = -a x*F x/(48*b x ^ 2*h x) := by
  unfold Z
  rw [hx.Lc_eq]
  unfold q L
  field_simp [hx.ha,hx.hu,hx.hv,hx.hb,hx.hh]
  ring

theorem Good.pade (hx : Good x) :
    padeB x*Z x - padeA x = 729*x^5*(11632*x-50287)/(2*b x ^ 2*h x) := by
  rw [hx.Z_eq]
  field_simp [hx.hb,hx.hh]
  unfold padeB padeA F b h a
  ring

theorem Good.P₀_eq (hx : Good x) :
    P₀ x = 16*b x*a x ^ 2*h x ^ 2 := by
  unfold P₀
  rw [hx.Lc_eq]
  unfold g₀ p alpha delta
  field_simp [hx.ha,hx.hb,hx.hu,hx.hv]
  ring

theorem Good.corr_eq (hx : Good x) :
    corr x = -1/(a x*h x*alpha x) := by
  have ha := hx.ha
  unfold corr gamma f c q L p alpha
  field_simp [ha,hx.hb,hx.hu,hx.hv,hx.hh]
  unfold phi omega a delta b h u v F
  ring

theorem Good.P₁_eq (hx : Good x) :
    P₁ x = -16*b x*a x*h x/alpha x := by
  unfold P₁
  rw [hx.P₀_eq, hx.corr_eq]
  field_simp [hx.alpha_ne,hx.ha,hx.hh]

theorem Good.P₁_ne (hx : Good x) : P₁ x ≠ 0 := by
  rw [hx.P₁_eq]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx.hb)
    hx.ha) hx.hh) hx.alpha_ne

theorem Good.exceptional_eq (hx : Good x) :
    exceptional x = -27*a x ^ 2*u x ^ 2/(16*b x ^ 3*F x) := by
  have ha := hx.ha
  unfold exceptional g₀ p H₀ q L alpha delta
  field_simp [ha,hx.hu,hx.hv,hx.hb,hx.hF]
  ring

theorem Good.exceptional_series (hx : Good x) :
    exceptional x = -27/80 - 8397*x/400 - 958581*x^2/1000 -
      27*x^3*tail x/(2000*b x ^ 3*F x) := by
  rw [hx.exceptional_eq]
  field_simp [hx.hb,hx.hF]
  unfold tail F b a u
  ring

#print axioms Good.Lc_eq
#print axioms Good.Z_eq
#print axioms Good.pade
#print axioms Good.P₀_eq
#print axioms Good.corr_eq
#print axioms Good.P₁_eq
#print axioms Good.P₁_ne
#print axioms Good.exceptional_eq
#print axioms Good.exceptional_series

end ThreeCubesResearch.CubicBalance.SkewAlgebra
