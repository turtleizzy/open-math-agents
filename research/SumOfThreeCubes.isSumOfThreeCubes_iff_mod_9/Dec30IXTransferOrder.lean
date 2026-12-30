import Dec30IXTransferMargin
import Dec30IXApexOrder

/-! Orders at the final two coefficients and the loss at a change of law. -/
namespace ThreeCubesResearch.IX.Transfer

open ThreeCubesResearch.IX.Apex (JetOrder Shear)

set_option maxHeartbeats 900000

variable {w z t m n n' v v' s s' r y : ℝ}

/-- If the right denominator is a unit in the shared direction, the
first-order condition alone gives the improved second-order precision.
The same inequality works with a linear right law. -/
theorem derivLower (hw : 0 ≤ w) (j : JetOrder (-z) m n s v)
    (e : Shear w m n n') (p : w-t ≤ m) (q : 2*w-t ≤ n') :
    -max z t ≤ v+s := by
  have hn : -t ≤ n := by
    by_contra! ht
    have a := e.right (by linarith)
    linarith
  exact le_trans (le_min (by linarith [le_max_left z t]) (by linarith [le_max_right z t]))
    j.second

theorem rightUnit (hw : 0 ≤ w) (j : JetOrder (-z) m n s v)
    (e : Shear w m n n') (k : JetOrder (2*w-t) (m+w) n' 0 v') :
    2*w-max z t ≤ min (2*w+v+s) (w+s+v') ∧
    (v'=w+v → 2*w-max z t ≤ w+v+min (w+s) (min (s+0) (w+0))) := by
  have p : w-t ≤ m := by linarith [k.value]
  have q : 2*w-t ≤ n' := by
    have a := k.first
    rw [min_eq_left (by linarith)] at a
    linarith
  have a := derivLower hw j e p q
  have b : 2*w-t ≤ v' := by
    have x := k.second
    rw [min_eq_left q] at x
    linarith
  refine ⟨le_min (by linarith) (by linarith [j.nonneg,le_max_right z t]),?_⟩
  intro l
  have c : 0 ≤ min (w+s) (min (s+0) (w+0)) := by
    have d := j.nonneg
    exact le_min (by linarith) (le_min (by linarith) (by linarith))
  linarith [le_max_right z t]

/-- In a run of equal quadratic laws the outgoing distinguished vector
has denominator valuation zero. When w is large the second coefficient
vanishes by the new bound on the right endpoint. -/
theorem Edge.second (e : Edge w z t) (hw : 3/100 ≤ w)
    (j : JetOrder (-z) m n 0 v) (k : JetOrder (2*w-t) (m+w) n' s' v')
    (hm : w-y ≤ m) (hy : 0 ≤ y) (hc : Cap w z t s' y) :
    w+H w z t < min (2*w+v+s') (w+v'+s') := by
  have a : -z ≤ m := by linarith [j.value]
  have b : -z ≤ v := by
    have q := j.combine
    rw [min_eq_left a] at q
    linarith
  have x := e.large hw a hm hy hc
  exact lt_min (by linarith [e.upper.1,k.nonneg]) (by linarith [k.combine])

/-- A change in the last coefficient forces a strict decrease relative
to the old resultant. The comparison uses exact curvature transport. -/
theorem Edge.cost (e : Edge w z t) (hr : 0 ≤ r)
    (j : JetOrder (-z) m n 0 v) (k : JetOrder (2*w-t) (m+w) n' s' (w+v))
    (f : Shear w m n n') (hv : v = -z+r)
    (hh : w+v+min (w+0) (min (0+s') (w+s')) ≤ w+H w z t) :
    t + 4/10000 < (z-r)/2 := by
  have u := e.w0
  have h := k.nonneg
  have a : -z ≤ m := by linarith [j.value]
  have b : -z ≤ n := by
    have g := j.first
    rw [min_eq_left a] at g
    linarith
  have g : v+min w s' ≤ H w z t := by
    have x : min (w+0) (min (0+s') (w+s')) = min w s' := by
      rw [add_zero,zero_add,min_eq_left (show s' ≤ w+s' by linarith)]
    rw [x] at hh
    linarith
  have small : s' < w := by
    by_contra! hx
    rw [min_eq_left hx] at g
    linarith [e.upper.1]
  rw [min_eq_right small.le] at g
  have y1 : m+w < 2*w-t := by
    by_contra! hx
    have k1 := k.combine
    rw [min_eq_left hx] at k1
    linarith [e.upper.2.2.1]
  have y2 := k.firstEq y1
  have y3 := k.forced y1
  have y4 : w+n ≤ m := by
    by_contra! hx
    have u1 := f.left hx
    linarith
  exact e.drop hr (by linarith)

#print axioms derivLower
#print axioms rightUnit
#print axioms Edge.second
#print axioms Edge.cost

end ThreeCubesResearch.IX.Transfer
