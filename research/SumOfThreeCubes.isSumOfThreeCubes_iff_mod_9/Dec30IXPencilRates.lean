import Mathlib

/-! Scale comparisons for sparse transitions and the overlap of the long pieces. -/
namespace ThreeCubesResearch.IX.Pencil

theorem planes_cost {h t v : ℝ} (hp : 0 < h) (ht : t ≤ 1375/1000*h)
    (hv : v ≤ (251/1000)*h+(251/1000)*t) : v < (3/5)*h := by
  linarith

theorem independent_cost {h d v : ℝ} (hp : 0 < h) (hd : d ≤ h/5000)
    (hv : v ≤ 3*d/2+3*(h+d)/4-h/2) : v < 251/1000*h := by
  linarith

theorem double_margin {a κ x h y : ℝ} (ha : 0 < a) (he : 10^12*κ = a)
    (hx : x ≤ a/2+5*κ/2) (hy : a+40*κ ≤ y) (hu : y ≤ (1+1/10^12)*h) :
    x < h/2 := by
  linarith

def Delete (N b d : ℝ) : Prop :=
  d ≤ 16/10^9*N ∨ d/11 ≤ 5/4*(b+6/10^12*N)

theorem delete_step {N b d : ℝ} (hp : 0 < N) (hb : 0 ≤ b)
    (h : Delete N b d) : b+d ≤ 15*b+17/10^9*N := by
  rcases h with h|h <;> linarith

theorem discarded {N d f g : ℝ} (hp : 0 < N) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (h1 : Delete N 0 d) (h2 : Delete N d f) (h3 : Delete N (d+f) g) :
    d+f+g < 5/10^6*N := by
  have h4 := delete_step hp le_rfl h1
  have h5 := delete_step hp hd h2
  have h6 := delete_step hp (add_nonneg hd hf) h3
  linarith

theorem overlap {N x y : ℝ} (hp : 0 < N)
    (hx : x ≤ 6/10^6*N) (hy : y ≤ 6/10^6*N) : x+y < N/10000 := by
  linarith

theorem whole_window {N a b : ℝ} (hp : 0 < N) (ha : a ≤ N+N/5000)
    (hb : 137/100*N-N/5000 ≤ b) (h : b-a ≤ 335/1000*a) : False := by
  linarith

#print axioms planes_cost
#print axioms independent_cost
#print axioms double_margin
#print axioms delete_step
#print axioms discarded
#print axioms overlap
#print axioms whole_window

end ThreeCubesResearch.IX.Pencil
