import Mathlib

/-! Interior slope and integer comparisons for zero-price laws. -/
namespace ThreeCubesResearch.IX.Switch

/-- At three equally spaced points a strict concave kink with a
positive right difference cannot be a capped line. -/
theorem kink {s t a e L M R : ℝ} (hs : 0 < s)
    (h1 : L = e*min (t-s) a) (h2 : M = e*min t a) (h3 : R = e*min (t+s) a)
    (hk : L+R < 2*M) (hr : M < R) :
    a < t+s ∧ t < a := by
  constructor
  · by_contra! h
    rw [min_eq_left h] at h3
    rw [min_eq_left (show t ≤ a by linarith)] at h2
    rw [min_eq_left (show t-s ≤ a by linarith)] at h1
    nlinarith
  · by_contra! h
    rw [min_eq_right h] at h2
    rw [min_eq_right (show a ≤ t+s by linarith)] at h3
    linarith

/-- Two nested triples with the same kink and positive right
differences are incompatible with a single capped line. -/
theorem interior {t a e : ℝ}
    (cmp : ∀ δ : ℝ, 0 < δ → ∃ s L M R : ℝ, 0 < s ∧ s < δ ∧
      L = e*min (t-s) a ∧ M = e*min t a ∧ R = e*min (t+s) a ∧
      L+R < 2*M ∧ M < R) : False := by
  obtain ⟨s,L,M,R,hs,-,h1,h2,h3,h4,h5⟩ := cmp 1 one_pos
  have h := kink hs h1 h2 h3 h4 h5
  obtain ⟨s',L',M',R',hs',hδ',h1',h2',h3',h4',h5'⟩ :=
    cmp (a-t) (by linarith [h.2])
  have h' := kink hs' h1' h2' h3' h4' h5'
  linarith [h'.1]

/-- After multiplying the slope inequalities by four, take the
integer lower bounds on the two neighboring denominator orders. -/
theorem kink_in {d k r e : ℕ} (_hs : d < 2*k)
    (hr : 4*k ≤ 2*d+3+2*r) (he : k+r ≤ e) :
    3*k ≤ e+d+1 ∧ 2*r+2 ≥ 4*k-2*d := by omega

theorem kink_out {d u r e : ℕ} (hs : d ≤ 2*u)
    (hr : 4*u+1 ≤ 2*d+2*r) (he : u+r ≤ e) :
    3*u+1 ≤ e+d ∧ 1 ≤ r := by omega

/-- Finite degree test. If the terminal denominator has no possible
active coefficient and X^d is present, the leading cross has width
at least d-u. -/
theorem through_seven {d k u a b : ℕ} (hd : 1 ≤ d) (hh : d ≤ 7)
    (hk : d < 2*k) (hu : d ≤ 2*u) (hku : k < d) (huu : u < d)
    (hi : 3*k ≤ a+d+1) (ho : 3*u+1 ≤ b+d)
    (ha : a ≤ d-1) (hb : b ≤ d)
    (hw : b = d → 2*d ≤ 3*u+1 → d-u+2*b ≤ d+7-1) :
    6 ≤ d ∧ 4 ≤ a ∧ 4 ≤ b := by
  have h5 : d ≠ 5 := by
    intro h
    subst d
    have hb5 : b = 5 := by omega
    have hu5 : u = 3 := by omega
    have hw5 := hw hb5 (by omega)
    omega
  interval_cases d <;> omega

#print axioms kink
#print axioms interior
#print axioms kink_in
#print axioms kink_out
#print axioms through_seven

end ThreeCubesResearch.IX.Switch
