import Dec30IXWideCost

/-! Incompatibility of consecutive changes through the change of basis on the intervening interval. -/
namespace ThreeCubesResearch.IX.Wide

set_option maxHeartbeats 600000

/-- The end of the interval is the base of the next change. All right
quantities in this statement have been scaled back to the old base. -/
structure Interval (A B Z R X l l' : ℝ) : Prop where
  A0 : 1 ≤ A
  A1 : A ≤ 1205/1000
  B0 : A ≤ B
  Z0 : 0 ≤ Z
  Z1 : Z ≤ 108/1000*A
  R0 : 0 ≤ R
  result : X=Z-R-(B-A)
  widths : 2*min l l'+X ≤ (1-3*L)*A

variable {A B Z R X l l' u v d d' : ℝ}

/-- The determinant of the two distinguished directions is nonzero.
Its integer coefficient gives the input bound on u. -/
theorem widths (hr : A-Z+R ≤ v+2*u)
    (hv : v ≤ τ*A-Z) (hd : d+l ≤ v-A/2)
    (hd' : d'+l' ≤ v-A/2+(B-A)/2)
    (hu : u ≤ max ((B-A)/2+d) d')
    (hc : X=Z-R-(B-A)) (hz : 0 ≤ Z) (hp : 0 ≤ R) :
    2*min l l'+X ≤ (1-3*L)*A := by
  unfold τ L at *
  rcases le_max_iff.mp hu with h|h
  · linarith [min_le_left l l']
  · linarith [min_le_right l l']

theorem Interval.negative (h : Interval A B Z R X l l')
    (hl : 1072/10000 < l) (hl' : 1072/10000*B < l') :
    X < 0 := by
  have k : 1072/10000 < min l l' :=
    lt_min hl (by linarith [h.A0,h.B0])
  have hh := h.widths
  unfold L at hh
  linarith [h.A1]

theorem Interval.impossible (h : Interval A B Z R X l l')
    (hl : 139/1000 < l) (hl' : 139/1000*B < l') (hx : -36/1000*B < X) :
    False := by
  have k : 139/1000 < min l l' :=
    lt_min hl (by linarith [h.A0,h.B0])
  have hh := h.widths
  unfold L at hh
  linarith [h.A1,h.Z1,h.R0,h.result]

#print axioms widths
#print axioms Interval.negative
#print axioms Interval.impossible

end ThreeCubesResearch.IX.Wide
