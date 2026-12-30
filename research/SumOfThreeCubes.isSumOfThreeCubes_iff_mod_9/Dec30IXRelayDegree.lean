import Mathlib

/-! The incoming degree and order bounds before normalization. -/
namespace ThreeCubesResearch.IX.Relay

/-- All orders and indices here are unnormalized integers. The two
conditionals are the two applications of inheritance and the gap bounds. -/
theorem predecessor {a b d l k h e c g j q : ℕ}
    (hab : a < b) (hbl : b < 4*l) (hl : l ≤ h)
    (hh : 2*a+4*h ≤ 4*e+3)
    (hj : 2*j < a) (hq : d ≤ 2*q) (hc : 2*c ≤ d) (hg : a < 2*g)
    (hf : c < g → e + h ≤ d)
    (hr : q > j → e + 2*h ≤ d + j ∧ e + j < a)
    (hk : e ≤ k + j) :
    4*l ≤ d ∧ e + j < a ∧ j < h ∧ a < 2*k ∧ q > j := by
  have hqj : q > j := by
    by_contra! hq'
    have hcg : c < g := by omega
    have hf' := hf hcg
    omega
  have hr' := hr hqj
  omega

/-- The X-order of the denominator is bounded below by u+i. -/
theorem room {a e i u : ℕ} (ha : 2*a ≤ 3*e)
    (hu : 3*u < a+e) (hi : 6*i ≤ e) :
    u + i < e := by omega

/-- In the inactive-denominator case the top X-index is too small. -/
theorem reverse_top {a e h k d j s : ℕ}
    (hk : e ≤ k+j) (he : 2*a+4*h ≤ 4*e+3)
    (ha : a < 4*h) (hs : s+j+k < a) (hd : d ≤ 2*e) :
    d+s < 2*e+h := by omega

#print axioms predecessor
#print axioms room
#print axioms reverse_top

end ThreeCubesResearch.IX.Relay
