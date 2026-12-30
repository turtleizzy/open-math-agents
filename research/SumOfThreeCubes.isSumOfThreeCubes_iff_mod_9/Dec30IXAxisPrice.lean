import Mathlib

/-! The limiting price and comparison of the two neighboring quadratic factors. -/
namespace ThreeCubesResearch.IX.Axis

theorem price {t z b γ : ℝ} (h : 2/3*(γ+z)-z ≤ b) (hs : γ+z ≤ t/4) :
    γ ≤ b + t/12 ∧ (b = 0 → 2*γ ≤ z) := by
  constructor
  · linarith
  · intro hb
    linarith

theorem no_plateau {t b γ x y : ℝ} (bound : γ ≤ b + t/12)
    (line : x + y*t ≤ γ) (slope : 1/4 ≤ y) (ht : 0 ≤ t) :
    t ≤ 6*(b-x) := by
  nlinarith

/-- Strict overlap of the two intervals rules out distinct factors. -/
theorem coverage {e x y q f z : ℝ} (he : 0 < e) (hz : 0 < z)
    (endpoint : min (q-3*e/4) (f-7*e/4) = 0)
    (loss : z = q - min q (f-e))
    (incoming : min q f ≤ 2*x) (outgoing : 5*e/4 ≤ 2*y)
    (alternative : x+y ≤ e ∨ y = e) :
    y = e ∧ 5*e/4 < 2*y := by
  have hm : 0 ≤ min (q-3*e/4) (f-7*e/4) := endpoint.ge
  obtain ⟨hq,hf⟩ := le_min_iff.mp hm
  have hr : min q (f-e) = 3*e/4 := by
    rcases min_eq_iff.mp endpoint with h|h
    · rw [min_eq_left (show q ≤ f-e by linarith [h.1])]
      linarith [h.1]
    · rw [min_eq_right (show f-e ≤ q by linarith [h.1])]
      linarith [h.1]
  have hq' : 3*e/4 < min q f := by rw [lt_min_iff]; constructor <;> linarith
  rcases alternative with h|h
  · linarith
  · exact ⟨h,by linarith⟩

/-- In leading reduction the initial pair is
  (Y²(uX + vY), Y²(sX + tY)).
At the end write w for the X² coefficient of the denominator, and l for
the X²Y coefficient of the residual. The following law has backward
values c and d. The price inputs concern the interior near each end. -/
structure Cubic (K : Type*) [Field K] (e b : ℝ) where
  x : ℝ
  y : ℝ
  q : ℝ
  f : ℝ
  z : ℝ
  u : K
  v : K
  s : K
  t : K
  w : K
  l : K
  c : K
  d : K
  len : 0 < e
  nonneg : 0 ≤ b
  endpoint : min (q-3*e/4) (f-7*e/4) = 0
  loss : z = q - min q (f-e)
  incoming : min q f ≤ 2*x
  outgoing : 5*e/4 ≤ 2*y
  alternative : x+y ≤ e ∨ y = e
  initial : u ≠ 0 ∨ v ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0
  first_fee : u ≠ 0 → 0 < b
  second_fee : v ≠ 0 → s = 0 → 0 < b
  last_fee : w ≠ 0 → 0 < b
  last_order : w = 0 → 0 < z
  backward : l*c-w*d ≠ 0
  compare : 5*e/4 < 2*y → c*s = d*u ∧ c*t = d*v

theorem Cubic.positive {K : Type*} [Field K] {e b : ℝ} (r : Cubic K e b) : 0 < b := by
  by_contra hb
  have hw : r.w = 0 := by_contra fun h => hb (r.last_fee h)
  have hu : r.u = 0 := by_contra fun h => hb (r.first_fee h)
  have hc : r.c ≠ 0 := by
    intro h
    exact r.backward (by rw [h,hw,mul_zero,zero_mul,sub_zero])
  have h := (coverage r.len (r.last_order hw) r.endpoint r.loss
    r.incoming r.outgoing r.alternative).2
  obtain ⟨hs,ht⟩ := r.compare h
  rw [hu,mul_zero] at hs
  have hs' := (mul_eq_zero.mp hs).resolve_left hc
  have hv : r.v = 0 := by_contra fun h => hb (r.second_fee h hs')
  rw [hv,mul_zero] at ht
  have ht' := (mul_eq_zero.mp ht).resolve_left hc
  exact r.initial.elim (· hu) fun h => h.elim (· hv) fun h' => h'.elim (· hs') (· ht')

theorem no_cubic_pair {K : Type*} [Field K] {e b e' b' : ℝ} (r : Cubic K e b)
    (r' : Cubic K e' b') (shared : min b b' = 0) : False := by
  have := lt_min r.positive r'.positive
  linarith

#print axioms price
#print axioms no_plateau
#print axioms coverage
#print axioms Cubic.positive
#print axioms no_cubic_pair

end ThreeCubesResearch.IX.Axis
