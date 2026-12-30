import Mathlib

/-! Consequences of carrying the angular X-order through the projection. -/
namespace ThreeCubesResearch.IX.Relay

/-- Equality one below the terminal residual degree would keep the
initial denominator degree active. -/
theorem persistent {E f q : ℝ} {u v j : ℕ} (hE : 0 < E)
    (hf : u*E ≤ f) (hq : q ≤ j*E) (he : q+E = f)
    (hs : v + 1 < u) (ha : q = j*E → j ≤ v) : u ≤ j := by
  by_contra! hj
  have ht : (j:ℝ)+1 ≤ u := by exact_mod_cast (show j+1 ≤ u by omega)
  have h' := mul_le_mul_of_nonneg_right ht (le_of_lt hE)
  have hq' : q = j*E := by linarith
  have h'' := ha hq'
  have ht' : (v:ℝ)+1 < u := by exact_mod_cast hs
  have hju : (j:ℝ) ≤ v := by exact_mod_cast h''
  have hlt := mul_lt_mul_of_pos_right (show (j:ℝ)+1 < u by linarith) hE
  linarith

/-- The incoming excess on its right side is bounded by the small
outgoing slope. In particular slope one is impossible. -/
theorem slope {a i u k e m h j : ℕ}
    (hu : 2*u+1 ≤ a+i) (hk : a < 2*k) (hh : a-u-i ≤ h)
    (hj : h ≤ j) (he : e = k+j) (hm : a = e+m+1) :
    2*m + 4 ≤ 3*i ∧ 2 ≤ i := by omega

#print axioms persistent
#print axioms slope

end ThreeCubesResearch.IX.Relay
