import RichmondArithmetic

namespace ThreeCubesResearch.RichmondArithmetic

/-- For n=9k the d=1 Richmond path covers every 3-adic unit class
already modulo nine. The direction (0,0,±1) is tangent modulo nine. -/
theorem at_nine : ∀ k r : ZMod 9, r.val%3≠0 →
    ∃ s : ZMod 9, s.val%3≠0 ∧
      let (a,_,c,d) := coord 1 k s
      a.val%3≠0 ∧ d.val%3≠0 ∧ c^2=0 ∧ (d=r ∨ -d=r) := by
  unfold coord H
  decide +kernel

#print axioms at_nine
end ThreeCubesResearch.RichmondArithmetic
