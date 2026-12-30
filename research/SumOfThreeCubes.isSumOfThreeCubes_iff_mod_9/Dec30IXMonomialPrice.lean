import Mathlib

/-! Rational prices and comparison of the two outside gaps. -/
namespace ThreeCubesResearch.IX.Monomial

/-- The shared rational value at the final actual gap. -/
theorem price {e h v M m z d J Z ρ μ D : ℝ}
    (hs : 3/5*(h+v-(z-μ)+D) ≤ h/2+D+ρ)
    (hd : Z+D+ρ < h/4)
    (hz : Z=(2*e-2)*v+z-d+J-M)
    (hu : d-v ≤ μ)
    (hr : m=z-d) :
    (2*e-2)*v+J-M < 3/2*ρ+1/2*m := by
  linarith

/-- The price β of the right law is bounded below by the last gap. -/
theorem lower {e v d J M ρ m B H t β : ℝ}
    (hp : (2*e-2)*v+J-M < 3/2*ρ+1/2*m)
    (hB : B=(2*e-3/2)*v-d-e*H)
    (hs : M < J+B+3*v)
    (ha : ρ ≤ β+e*(H-v-t)) :
    e*(v+t-H/3) - 7*v/3 + (2*d-m)/3 < β := by
  linarith

/-- The first gap gives the opposite bound. -/
theorem upper {e w v D z c d d' α A B M r β H H' y t t' : ℝ}
    (hA : A=(e+5/2)*w-c-e*H)
    (hB : B=(2*e-3/2)*(v+D)-d-d'-e*H)
    (hm : r+2*(e-1)*(v+D)-d-d'-e*t ≤ M)
    (hs : M < α+A+4*w)
    (ha : α+β < B+e*(H-w-y))
    (hr : r=z+2*w-c)
    (ht : t-t'=D+H-H') :
    β < e*(D-H'+t'-y)+9*w/2-z+(v+D)/2 := by
  linarith [congrArg (fun x : ℝ => e*x) ht]

/-- Combining the two ends, with all unscaled lengths. -/
theorem interval {e w v D z y d β H t m : ℝ}
    (he : 0 ≤ e) (hz : 0 ≤ z) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hl : e*(v+t-H/3) - 7*v/3 + (2*d-m)/3 < β)
    (hu : β < e*(D-H+t-y)+9*w/2-z+(v+D)/2)
    (hm : m ≤ z+2*w+2*D) :
    6*e*(v+2*H/3-D) < 31*w+17*v+7*D := by
  linarith [mul_nonneg he hy]

theorem length {e w v D H : ℝ}
    (he : 78 ≤ e) (hv : 0 < v)
    (hw : w ≤ H+D)
    (hh : H ≤ 2*v)
    (hl : 6*e*(v+2*H/3-D) < 31*w+17*v+7*D) :
    H < D := by
  by_contra! h
  have ha : v/3 ≤ v+2*H/3-D := by linarith
  have hb := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ e)
  linarith [mul_le_mul_of_nonneg_right he hv.le]

#print axioms price
#print axioms lower
#print axioms upper
#print axioms interval
#print axioms length

end ThreeCubesResearch.IX.Monomial
