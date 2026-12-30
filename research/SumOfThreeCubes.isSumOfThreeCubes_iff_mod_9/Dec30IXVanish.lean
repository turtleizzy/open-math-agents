import Mathlib

/-! Scalar pressure and the necessary complete side cancellation at W = 2. -/
namespace ThreeCubesResearch.IX.Vanish

/-- The archimedean estimate for each cross with the right law gives two
possibilities for the denominator comparison. -/
theorem scalar_pair {e l m i d s t z z' r : ℝ}
    (he : 30 ≤ e) (helm : e = l+m) (hlm : l ≤ m)
    (hr : 0 ≤ r) (hd : d < 2*m+1)
    (hs : 3*s < z+3*r) (ht : 3*t < z'+3*r-2)
    (h1 : z < 2*e+2*m+1/2-d-r ∨ s < 2*e-3*m+3/2-r-i)
    (h2 : z' < 2*e+2*m+1-d-r ∨ t < 2*e-3*m+1-r-i)
    (hi : 0 ≤ i) :
    3*s < 2*e+2*m+1/2-d+2*r ∧ 3*t < 2*e+2*m-1-d+2*r := by
  exact ⟨by rcases h1 with h|h <;> linarith, by rcases h2 with h|h <;> linarith⟩

/-- Common finite inequalities when the two outer products tie below
the central one. -/
structure Side (e l m i c d s t u v r b H : ℝ) : Prop where
  mult : 30 ≤ e
  sum : e = l+m
  order : l ≤ m
  slope : 1 ≤ i
  cost : 2*i ≤ l
  left : 4*i ≤ c
  right : 0 ≤ d
  price : 0 ≤ r
  first : 3*l/2-13/4+3*i+d/2 < b
  up : 0 ≤ u
  vp : 0 ≤ v
  uh : u < 2*m+1-d-r
  uc : u+i < 2*l+3/2-c-min r b
  vc : v < 2*l+1-c-min r b
  sh : 3*s < 2*e+2*m+1/2-d+2*r
  th : 3*t < 2*e+2*m-1-d+2*r
  heq : H = s+u-1
  heq' : H = t+v-i

variable {e l m i c d s t u v r b H : ℝ}

theorem coarse_ranges (h : Side e l m i c d s t u v r b H) :
    s < 3*e+1-i ∧ t < 3*e+1-i ∧ t < 3*e := by
  rcases h with ⟨he,h0,_,hi,hc,_,hd,_,_,hu,_,hur,_,_,hs,ht,_,_⟩
  exact ⟨by linarith,by linarith,by linarith⟩

/-- The two support counts are incompatible. -/
theorem must_cancel (h : Side e l m i c d s t u v r b H) {n : ℝ}
    (hn : 2*e+1/2+H < n)
    (hc : n ≤ i+s+u+t+v+1) (hw : n ≤ 3*e+1+u+v) : False := by
  rcases h with ⟨he,h0,hm,hi,hl,hc0,hd,hr,hb,hu,hv,hur,huc,hvc,hs,ht,hH,hH'⟩
  have hL : 2*e-2*i-3/2 < H := by linarith only [hn,hc,hH,hH']
  rcases le_total r b with h|h
  · rw [min_eq_left h] at hvc
    linarith only [hL,hH',ht,hvc,hi,hr,hc0,hd,hm,h0]
  · rw [min_eq_right h] at huc hvc
    linarith only [hL,hn,hw,huc,hvc,hb,hc0,hd,hi,hm,h0,hl]

/-- Overlap of the two outer ranges is necessary for cancellation. -/
theorem cancellation_caps (h : Side e l m i c d s t u v r b H)
    (hov : 3*e+1-i ≤ s+t) :
    e/4+l+7/8-3*i/4+d/2 < r ∧
    u < e/4+1-17*i/4-d/2 ∧ v < e/4+1/2-13*i/4-d/2 := by
  rcases h with ⟨_,h0,hm,hi,_,hc,_,_,hb,_,_,_,hu,hv,hs,ht,_,_⟩
  have hL : e/4+l+7/8-3*i/4+d/2 < r := by linarith
  refine ⟨hL,?_⟩
  rcases le_total r b with h|h
  · rw [min_eq_left h] at hu hv
    exact ⟨by linarith,by linarith⟩
  · rw [min_eq_right h] at hu hv
    exact ⟨by linarith,by linarith⟩

#print axioms scalar_pair
#print axioms coarse_ranges
#print axioms must_cancel
#print axioms cancellation_caps

end ThreeCubesResearch.IX.Vanish
