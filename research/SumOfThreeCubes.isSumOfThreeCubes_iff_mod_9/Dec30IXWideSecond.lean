import Dec30IXWideScale
import Dec30IXApexOrder

/-! First derivative matching rules out a second-coefficient change using the separate integer bound. -/
namespace ThreeCubesResearch.IX.Wide

open ThreeCubesResearch.IX.Apex (JetOrder Shear)

set_option maxHeartbeats 1200000

noncomputable section

def Bound (w z t : ℝ) := min (H w z t) (2*τ*w-z-t-(L-σ))

def Cap (w z t s g y : ℝ) : Prop :=
  s ≤ max (-Δ+2*U*w+g-c*t)
       (max (-Δ+(2*τ-1)*w+g+(1-c)*z-t)
           (ρmax-2*Δ*w-y+(1-c)*z-c*t))

variable {w z t s m y g n n' v v' : ℝ}

theorem bar {x : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hx : x ≤ H w z t) :
    x ≤ 2*τ*w-c*z-c*t-Δ := by
  unfold H U c τ Δ at *
  rcases le_max_iff.mp hx with h|h <;> linarith

theorem noCritical (hw : 0 ≤ w) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hc : Cap w z t w g y) (hg : g ≤ U-κ*w-c*y)
    (hb : -z ≤ m) (hb' : -t ≤ m) (hm : w-y ≤ m)
    (hh : m ≤ H w z t) : False := by
  have h := bar hw hz ht hh
  unfold Cap at hc
  unfold U c τ Δ κ ρmax at *
  rcases le_max_iff.mp hc with b|b
  · linarith
  rcases le_max_iff.mp b with b|b <;> linarith

theorem second
    (hw : 0 ≤ w) (hw' : w ≤ W) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (j : JetOrder (-z) m n 0 v) (k : JetOrder (2*w-t) (m+w) n' s v')
    (e : Shear w m n n') (hr : 2*w-t ≤ v'+3*s)
    (hc : Cap w z t s g y) (hg : g ≤ U-κ*w-c*y)
    (hm : w-y ≤ m) :
    w+Bound w z t < min (2*w+v+s) (w+v'+s) := by
  have hx := coarse w z t hw' hz ht
  have h1 : Bound w z t < w-max z t := (min_le_right _ _).trans_lt hx
  have h2 := le_max_left z t
  have h3 := le_max_right z t
  have a : -z ≤ m := by linarith [j.value]
  have b : -z ≤ n := by
    have f := j.first
    rw [min_eq_left a] at f
    linarith
  have q : -z ≤ v := by
    have f := j.second
    rw [min_eq_left b] at f
    linarith
  refine lt_min (by linarith [k.nonneg]) ?_
  by_contra! x
  have low : m+w < 2*w-t := by
    have p := k.second
    rcases min_le_iff.mp p with r|r
    · linarith
    rcases min_le_iff.mp e.low with f|f <;> linarith
  have y1 := k.firstEq low
  have y2 := k.forced low
  have y3 : m < w+n := by
    rcases min_le_iff.mp e.low with f|f <;> linarith
  have y4 := e.left y3
  have es : s=w := by linarith
  rw [es] at hc
  have h4 : m ≤ H w z t := by
    apply le_trans _ (show Bound w z t ≤ H w z t from min_le_left _ _)
    linarith
  exact noCritical hw hz ht hc hg a (by linarith) hm h4

#print axioms bar
#print axioms noCritical
#print axioms second

end

end ThreeCubesResearch.IX.Wide
