import Dec30IXChainBounds
import Dec30IXChainLength
import Dec30IXChainRoots

/-! The finite conditional obstruction for a chain with a Window change. -/
namespace ThreeCubesResearch.IX.Chain

/-- No such tuple of finite degrees and relative run lengths exists.
The last four hypotheses are the two coverage bounds and the two
resultant bounds, with all lengths measured in units of the P-run. -/
theorem no_chain {e l m i a b p d g h : ℕ} {r x y : ℝ}
    (he : 1000 ≤ e) (hs : l+m = e) (hl : l ≤ m)
    (ha : e+l = a) (hb : e+m+1 = b)
    (hw : 100*(9*i+2*(m-l)) ≤ 39*e)
    (hh : a+1 ≤ 2*h + 3*i)
    (hp : p < a) (hp' : 0 < p) (hc : 2*a + 4*h ≤ 4*p + 3)
    (hd : p+2*h ≤ d) (hd' : d ≤ 2*p) (hg : g ≤ 2*d)
    (hr : 0 < r)
    (hx : (2:ℝ)*a-3 + 4*h ≤ 4*p*x)
    (hy : (2*d-1 : ℝ)*r ≤ 4*p*y)
    (hu : (2*d-1 : ℝ)*y+4*(b+h-1)*x ≤ 3*(2*(b:ℝ)-1))
    (hl' : (2*(a:ℝ)-3)*x+4*g*y ≤ (6*g+3)*r) : False := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    bounds he hs hl ha hb hw hh hp hc hd hd' hg
  apply incompatible (e:=e) (by exact_mod_cast he) (by exact_mod_cast hp')
    (by positivity) hr (by exact_mod_cast h₀) (by exact_mod_cast h₁)
    (by exact_mod_cast h₂) (by exact_mod_cast h₃) (by exact_mod_cast h₄)
    (by exact_mod_cast h₅) (by exact_mod_cast h₆) hx hy hu hl' (by positivity)

#print axioms no_chain

end ThreeCubesResearch.IX.Chain
