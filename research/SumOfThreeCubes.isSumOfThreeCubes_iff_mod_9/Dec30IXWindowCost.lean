import Mathlib

/-! The integral degree threshold for the opposite-gap comparison. -/
namespace ThreeCubesResearch.IX.Window

/-- In the equal-height calculation, k is the intervening degree
minus a+b. The test uses the failure of the proposed degree bound. -/
theorem budget {e l m a b i j o q k r n : ℤ}
    (he : e=l+m) (ha : a=e+l) (hb : b=e+m+1)
    (hl : 2*i+o ≤ l) (hm : l ≤ m) (hi : 1 ≤ i)
    (hi' : j ≤ i)
    (ho : 0 ≤ o) (hq : 0 ≤ q)
    (hq' : q ≤ m) (hk' : 0 ≤ k+1+j) (hr' : 0 ≤ r)
    (hr : r ≤ i+k+1+j)
    (hn : a-i ≤ n)
    (hk : 8*(a+b+k) < 25*e+4*(o-q)) :
    0 ≤ 6*m-12+14*i+4*o-2*q-4*j-4*k ∧
    0 ≤ 10*m-11+14*i+4*o-2*(q+j+k) ∧
    4*r ≤ 8*m-2*l-27+32*i+8*o-4*q-8*j-8*k ∧
    4*(r+1+(l-m+k+j)) ≤ 8*m-2*l-27+32*i+8*o-4*q-8*j-8*k ∧
    4*(r+1) ≤ 12*m-10*l-25+32*i+8*o-4*q-4*k ∧
    a-2*m+1 ≤ n ∧ l-m+k+j < n := by
  omega

#print axioms budget

end ThreeCubesResearch.IX.Window
