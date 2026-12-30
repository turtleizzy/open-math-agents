import Dec30IXTransferScale

/-! The size comparison and the strict decrease on an exceptional quadratic edge. -/
namespace ThreeCubesResearch.IX.Transfer

set_option maxHeartbeats 900000

noncomputable section

/-- The power of B available above the common base 1+(d-1)w. -/
def H (w z t : ℝ) : ℝ :=
  max (1444/1000*w-z-64/100*t-92/1000)
      (1444/1000*w-64/100*z-t-92/1000)

structure Edge (w z t : ℝ) : Prop where
  w0 : 0 ≤ w
  w1 : w ≤ 97/1000
  z0 : 0 ≤ z
  z1 : z ≤ 88/1000
  t0 : 0 ≤ t
  t1 : t ≤ 88/1000

variable {w z t s m y u v r : ℝ}

theorem coarse (hw : w ≤ 97/1000) (a : 0 ≤ z) (b : 0 ≤ t) :
    444/1000*w-z-t-56/1000 < -max z t := by
  rcases le_total z t with h|h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

theorem Edge.upper (e : Edge w z t) :
    H w z t < w-z ∧ H w z t < w-t ∧
    H w z t < (w-z-t)/2 ∧
    (w ≤ 3/100 → H w z t < -max z t) := by
  obtain ⟨w₀,w₁,z₀,z₁,t₀,t₁⟩ := e
  unfold H
  refine ⟨max_lt (by linarith) (by linarith),max_lt (by linarith) (by linarith),
      max_lt (by linarith) (by linarith),?_⟩
  intro h
  rcases le_total z t with x|x
  · rw [max_eq_right x]
    exact max_lt (by linarith) (by linarith)
  · rw [max_eq_left x]
    exact max_lt (by linarith) (by linarith)

/-- The upper bound on s from the extra integer, after substituting
the coefficient bounds and the coprime part of the midpoint lift. -/
def Cap (w z t s y : ℝ) : Prop :=
  s ≤ 93/1000 + 36/100*z - 64/100*t -
    min (146/100*w+64/100*y) (184/1000*w+y)

/-- The smaller of the two estimates on the right quadratic term
already rules out a change in the second coefficient. -/
theorem Edge.large (e : Edge w z t) (hw : 3/100 ≤ w)
    (hm : -z ≤ m) (hm' : w-y ≤ m) (hy : 0 ≤ y)
    (hc : Cap w z t s y) :
    H w z t + s < min (2*w-t) (m+w) := by
  obtain ⟨w₀,w₁,z₀,z₁,t₀,t₁⟩ := e
  unfold Cap at hc
  have a : H w z t ≤ 1444/1000*w-64/100*z-64/100*t-92/1000 := by
    unfold H
    exact max_le (by linarith) (by linarith)
  rcases le_total (146/100*w+64/100*y) (184/1000*w+y) with u|u
  · rw [min_eq_left u] at hc
    exact lt_min (by linarith) (by linarith)
  · rw [min_eq_right u] at hc
    exact lt_min (by linarith) (by linarith)

theorem Edge.drop (e : Edge w z t) (hr : 0 ≤ r)
    (hh : (w-2*z+r)/2 ≤ H w z t) :
    t + 4/10000 < (z-r)/2 := by
  obtain ⟨w₀,w₁,z₀,z₁,t₀,t₁⟩ := e
  unfold H at hh
  rcases le_max_iff.mp hh with h|h <;> linarith

#print axioms coarse
#print axioms Edge.upper
#print axioms Edge.large
#print axioms Edge.drop

end

end ThreeCubesResearch.IX.Transfer
