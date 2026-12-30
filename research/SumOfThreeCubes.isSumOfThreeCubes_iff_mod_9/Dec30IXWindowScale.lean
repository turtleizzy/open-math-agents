import Mathlib

/-! Height comparisons for a rational direction in the preceding gap. -/
namespace ThreeCubesResearch.IX.Window

/-- An integral coefficient has a lower bound after undoing the weight
on the last shared direction. This bounds the new weighted order by
looking at a coefficient in the old basis. -/
theorem second_order {b m w o j k u ξ c : ℝ}
    (hc : c ≤ j*w) (hξ : (m-o-1)*w ≤ ξ)
    (h : b*w+ξ-c ≤ u+(b+k)*w) :
    (m-o-1-j-k)*w ≤ u := by linarith

/-- The price of the outer zero-price law before scaling. -/
theorem price {e i m b d D w r α β : ℝ}
    (hc : (2*e-5/2+3*i)*w-α < 3*r)
    (hb : α+r < (m+1/2)*w-d+(b-1/2)*D) (hr : r ≤ β) :
    (e-m/2-3/2+3*i/2)*w+d/2-(b-1/2)/2*D < β := by linarith

/-- The threshold for the individual coefficient indices. -/
theorem right_end {l m e a b i j o q k w D A c u d β I : ℝ}
    (he : e = l+m) (hb : b = e+m+1)
    (hD : 2*D ≤ w) (hd : q*w ≤ d)
    (hu : (m-q-1-j-k)*w ≤ u)
    (hA : A ≤ (l+1/2-2*i-o)*w+(a+1/2)*D-c)
    (hβ : (e-m/2-3/2+3*i/2)*w+d/2-(b-1/2)/2*D < β)
    (hI : I = (a+i)*D-c+u)
    (hK : 0 ≤ 3*m/2-3+7*i/2+o-q/2-j-k) :
    (2*m-l/2-27/4+8*i+2*o-q-2*j-2*k)*D < I-A+β := by
  rw [hb,he] at hβ
  have ht := mul_le_mul_of_nonneg_left hD hK
  linarith

/-- The length available before imposing the multiplicity truncation. -/
theorem length {l m e a b i j o q k w D A c u M d β : ℝ}
    (he : e = l+m) (ha : a = e+l) (hb : b = e+m+1)
    (hD : 2*D ≤ w) (hc : (i+j)*D ≤ c)
    (hu : (m-q-1-j-k)*w ≤ u) (hu' : u < (m+1/2)*w-d)
    (hA : A ≤ (l+1/2-2*i-o)*w+(a+1/2)*D-c)
    (hβ : (e-m/2-3/2+3*i/2)*w+d/2-(b-1/2)/2*D < β)
    (hM : 2*m*w-d ≤ M)
    (hK : 0 ≤ 5*m/2-11/4+7*i/2+o-(q+j+k)/2) :
    (3*m-5*l/2-25/4+8*i+2*o-q-k)*D < M-A+β := by
  rw [hb,he] at hβ
  rw [ha,he] at hA
  have ht := mul_le_mul_of_nonneg_left hD hK
  linarith

/-- The other endpoint lies strictly before the support reaches its
top degree. -/
theorem left_end {a m i j w D I c u d M : ℝ}
    (hD : 2*D ≤ w) (hD' : 0 ≤ D) (hm : 1/2 ≤ m)
    (hc : (i+j)*D ≤ c) (hj : 0 ≤ j)
    (hI : I = (a+i)*D-c+u) (hM : 2*m*w-d ≤ M)
    (hu : u < (m+1/2)*w-d) :
    I-M < (a-2*m+1)*D := by
  have ht := mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hm)
  have ht' := mul_nonneg hj hD'
  linarith

#print axioms second_order
#print axioms price
#print axioms right_end
#print axioms length
#print axioms left_end

end ThreeCubesResearch.IX.Window
