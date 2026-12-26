import Dec26HQAtThree
import Dec26HQMixed
import Dec26HQSmall

/-! A restriction at every rational parameter of the normalized identity. -/
namespace ThreeCubesResearch.QuarticTrace

theorem normalized {a b c d e f l j m : ℚ} {k : ℤ}
    (h : ∀ t, long a b c d t ^ 2 + 3*short e f l j t ^ 2=base a b c t ^ 3+m)
    (hm : padicValRat 3 m = -2+6*k) (t : ℚ) :
    padicValRat 3 (short e f l j t) ≠ -2+3*k := by
  have h₀ := compare h
  by_cases he : e=0
  · subst e
    exact ((small h₀).elim (noncube hm) (nonsquare hm)).elim
  obtain ⟨B,rfl,hN⟩ := normalize h₀ he
  by_cases hc : c=0
  · subst c
    exact pure_avoid hN he hm t
  by_cases hb : B=0
  · subst B
    exact even_avoid hN he hc hm t
  exact (noncube hm (mixed hN he hb hc)).elim

#print axioms normalized
end ThreeCubesResearch.QuarticTrace
