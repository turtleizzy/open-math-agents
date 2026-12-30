import Mathlib

/-! Two directional recurrences and their length bound. -/
namespace ThreeCubesResearch.IX.Width

/-- Forward recurrence of a nonzero initial X-order. -/
theorem forward {d a b f e r u j I : ℕ}
    (hf : 3*f+1=d+a) (he : 3*e+1=a+b)
    (hr : a=f+r+1) (hpos : 1 ≤ r)
    (hu : a ≤ 2*u) (ho : u+j ≤ e)
    (hw : r+2*I ≤ 2*j) :
    0 < j ∧ 3*a+6*I ≤ d+2*b := by omega

/-- Reverse recurrence of a terminal Y-order at least two.
The same bounds apply at order one if the projected pair agrees. -/
theorem backward {d a b f e l k h j I : ℕ}
    (hf : 3*f+1=d+a) (he : 3*e+1=a+b)
    (hl : a=e+l) (hpos : 2*h ≤ l)
    (hk : a < 2*k) (ho : k+j ≤ f+1)
    (hw : l+2*I ≤ 2*j) :
    h ≤ j ∧ 3*a+6*I ≤ 2*d+b := by omega

/-- The finite-difference potential strictly increases every two
steps, since successive indicators cannot both vanish. -/
theorem pair_gain {d a b c I J : ℕ}
    (h : 3*a+6*I ≤ d+2*b) (h' : 3*b+6*J ≤ a+2*c)
    (hij : 1 ≤ I+J) :
    2*a+b+6 ≤ d+2*c := by omega

/-- A uniform length bound for an oriented string with the displayed
local inequalities. N counts pairs of successive changes. -/
theorem path {N D : ℕ} {d I : ℕ → ℕ}
    (hd : ∀ i ≤ 2*N+1, d i ≤ D)
    (h : ∀ i < 2*N, 3*d (i+1)+6*I i ≤ d i+2*d (i+2))
    (hI : ∀ j < N, 1 ≤ I (2*j)+I (2*j+1)) : 2*N ≤ D := by
  have growth : ∀ j ≤ N, 2*d 1 + d (2*j)+6*j ≤ d 0+2*d (2*j+1) := by
    intro j
    induction j with
    | zero => simp; omega
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      have hp := pair_gain (h (2*j) (by omega)) (h (2*j+1) (by omega)) (hI j hj)
      rw [show 2*j+1+2=2*j+2+1 by omega] at hp
      rw [Nat.mul_succ]
      omega
  have hg := growth N le_rfl
  have h₀ := hd 0 (by omega)
  have h₁ := hd (2*N+1) le_rfl
  omega

#print axioms forward
#print axioms backward
#print axioms pair_gain
#print axioms path

end ThreeCubesResearch.IX.Width
