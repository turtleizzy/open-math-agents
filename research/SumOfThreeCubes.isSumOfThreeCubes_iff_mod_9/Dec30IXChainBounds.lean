import Mathlib

/-! Bounds in the comparison of two consecutive run lengths. -/
namespace ThreeCubesResearch.IX.Chain

/-- The parameter inequality used before taking integer bounds. -/
theorem limit_bound {i x z c y W : ℝ}
    (hi : 0 ≤ i) (hx : 0 ≤ x) (hw : 2 ≤ W)
    (hz : z ≤ 19/100) (hc : 2*i*W ≤ c)
    (hy : c+x*W/2 ≤ y)
    (h : y+2*c-3*i+x*W/2 ≤ 2*z) :
    9*i+2*x < 39/100 := by
  nlinarith [mul_nonneg hi (sub_nonneg.mpr hw),
    mul_nonneg hx (sub_nonneg.mpr hw)]

/-- Width hypothesis sufficient for all the earlier finite degree restrictions. -/
theorem width {e l m i a b : ℕ}
    (he : 1000 ≤ e) (hs : l + m = e) (hl : l ≤ m)
    (ha : e+l = a) (hb : e+m+1 = b)
    (hw : 100 * (9*i + 2*(m-l)) ≤ 39*e) :
    b < 4*l ∧ 6*i ≤ e ∧ 2 ≤ l ∧ a < b := by omega

/-- Integer constants before estimating the two normalized run lengths.
Here p is the incoming multiplicity, d the preceding degree, g the degree
one step farther back, and h the preceding terminal Y-order. -/
theorem bounds {e l m i a b p d g h : ℕ}
    (he : 1000 ≤ e) (hs : l + m = e) (hl : l ≤ m)
    (ha : e+l = a) (hb : e+m+1 = b)
    (hw : 100 * (9*i + 2*(m-l)) ≤ 39*e)
    (hh : a+1 ≤ 2*h + 3*i)
    (hp : p < a) (hc : 2*a + 4*h ≤ 4*p + 3)
    (hd : p+2*h ≤ d) (hd' : d ≤ 2*p) (hg : g ≤ 2*d) :
    14*e + 15 ≤ 10*a ∧ 5*b ≤ 8*e ∧ 17*e+25 ≤ 25*h ∧
    136*e+25 ≤ 50*d ∧ g ≤ 6*e ∧
    19*p + 15 ≤ 10*a + 20*h ∧ 19*p + 5 ≤ 10*d := by omega

#print axioms limit_bound
#print axioms width
#print axioms bounds

end ThreeCubesResearch.IX.Chain
