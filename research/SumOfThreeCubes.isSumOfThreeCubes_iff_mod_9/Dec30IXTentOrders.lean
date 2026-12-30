import Mathlib

/-! The integer consequences of the single interior kink. -/
namespace ThreeCubesResearch.IX.Tent

/-- A general form of the slope identity. Here e₀,e are the two
axial orders and c,p the orders of the outer denominators. -/
theorem slope {a k u e₀ e c p : ℤ} (hc : e₀=k+c) (hp : e=u+p)
    (h : (4*k-2*a-1)*(4*e-2*a+1) =
      (4*u-2*a+1)*(4*e₀-2*a+3)) :
    (4*k-2*a-1)*p = (4*u-2*a+1)*(c+1) := by
  rw [hc,hp] at h
  linarith

/-- When the terminal denominator of the preceding law has Y-order
zero, the incoming kink bound determines k and hence p. -/
theorem flat {a k u e p : ℤ}
    (hk : a < 2*k) (hk' : 3*k ≤ k+a+1) (hu : 2*u ≥ a)
    (hp : e=u+p)
    (h : (4*k-2*a-1)*(4*e-2*a+1) =
      (4*u-2*a+1)*(4*k-2*a+3)) :
    2*k=a+1 ∧ e=5*u-2*a+1 ∧ p=4*(k+u-a)-1 ∧ 3 ≤ p := by
  have q := slope (c:=0) (e₀:=k) (by ring) hp h
  have r : 4*k-2*a-1=1 := by omega
  rw [r] at q
  omega

/-- Dropping the two integral kink bounds into the new ratio
makes the total width of the outer determinant strictly larger
than the width of the middle residual. -/
theorem widths {a k u e₀ e c p : ℤ}
    (hc : e₀=k+c) (hp : e=u+p)
    (hk : 3*k ≤ e₀+a+1) (hu : 3*u+1 ≤ e+a)
    (hk' : a < 2*k) (hu' : 2*u ≥ a) :
    0 < k+u-a ∧ 2*(k+u-a) < c+1+p := by omega

#print axioms slope
#print axioms flat
#print axioms widths

end ThreeCubesResearch.IX.Tent
