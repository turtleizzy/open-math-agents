import Dec30STLinear

/-! A sum of three terms with different finite orders of vanishing cannot cancel. -/
namespace ThreeCubesResearch.ST

open Polynomial Finset Function NX.Step

set_option maxHeartbeats 250000

variable {F : Type*} [Field F] {a b p k t d : ℕ} [CharP F p]

theorem companion (z : F) {f g h : F[X]} (e : f+g+h=0) (nf : f≠0) :
    (g≠0 ∧ rootMultiplicity z g ≤ rootMultiplicity z f) ∨
    (h≠0 ∧ rootMultiplicity z h ≤ rootMultiplicity z f) := by
  by_contra! m
  apply (rootMultiplicity_le_iff nf z _).mp le_rfl
  have big (u : F[X]) (r : u≠0 → rootMultiplicity z f < rootMultiplicity z u) :
      (X-C z)^(rootMultiplicity z f+1) ∣ u := by
    by_cases n : u=0
    · rw [n]; exact dvd_zero _
    exact (le_rootMultiplicity_iff n).mp (r n)
  have eq : f = -(g+h) := by linear_combination e
  conv_rhs => rw [eq]
  exact dvd_neg.mpr (dvd_add (big _ m.1) (big _ m.2))

theorem no_tie (z : F) {f g h : F[X]} (w : f≠0 ∨ g≠0 ∨ h≠0)
    (i : f≠0 → g≠0 → rootMultiplicity z f ≠ rootMultiplicity z g)
    (j : f≠0 → h≠0 → rootMultiplicity z f ≠ rootMultiplicity z h)
    (l : g≠0 → h≠0 → rootMultiplicity z g ≠ rootMultiplicity z h) :
    f+g+h≠0 := by
  intro e
  have u := companion z e
  have v := companion z (show g+h+f=0 by linear_combination e)
  have r := companion z (show h+f+g=0 by linear_combination e)
  clear e
  generalize rootMultiplicity z f = x, rootMultiplicity z g = y, rootMultiplicity z h = w' at *
  grind only

#print axioms no_tie

end ThreeCubesResearch.ST
