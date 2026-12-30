import Dec30SupportZero

/-! Two active primes share a nonzero coordinate which differs from the center at each. -/
namespace ThreeCubesResearch.Support

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder Axes
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}


def Two (R : Fin 3 → Prop) := (R 0 ∧ R 1) ∨ (R 1 ∧ R 2) ∨ (R 2 ∧ R 0)

theorem pair_inter {R S : Fin 3 → Prop} (r : Two R) (s : Two S) :
    ∃ i, R i ∧ S i := by
  rcases r with h|h|h <;> rcases s with g|g|g
  · exact ⟨0,h.1,g.1⟩
  · exact ⟨1,h.2,g.1⟩
  · exact ⟨0,h.1,g.2⟩
  · exact ⟨1,h.1,g.2⟩
  · exact ⟨1,h.1,g.1⟩
  · exact ⟨2,h.2,g.1⟩
  · exact ⟨0,h.2,g.1⟩
  · exact ⟨2,h.1,g.2⟩
  · exact ⟨2,h.1,g.1⟩

theorem two_of_three {S : Fin 3 → Prop} (h : ¬∀ i, S i)
    (x : S 1 → S 2 → S 0) (y : S 2 → S 0 → S 1) (z : S 0 → S 1 → S 2) :
    Two (fun i => ¬S i) := by
  have t : ¬(S 0 ∧ S 1 ∧ S 2) := by
    rintro ⟨a,b,c⟩
    exact h (by intro i;fin_cases i;exact a;exact b;exact c)
  unfold Two
  tauto

theorem two (f : Fixed n D A E T) (hp : p.Prime)
    (nd : D≠0) (hn : ∀ y : ℤ, y^3≠n)
    (s : Slow g b T) (rate : 5*g<2*b) (a : Active D A T p) :
    Two (fun i => ¬Silent D A T p i) := by
  apply two_of_three _ (silent_turn 0 f hp s rate)
    (silent_turn 1 f hp s rate) (silent_turn 2 f hp s rate)
  obtain ⟨i,h⟩ := a
  exact fun v => h (agreement f hp nd hn v i)

theorem both (f : Fixed n D A E T) (hp : p.Prime) (hq : ℓ.Prime)
    (nd : D≠0) (hn : ∀ y : ℤ, y^3≠n)
    (s : Slow g b T) (rate : 5*g<2*b) (a : Active D A T p) (c : Active D A T ℓ) :
    ∃ i, A i≠0 ∧ ¬Agrees D A T p i ∧ ¬Agrees D A T ℓ i := by
  obtain ⟨i,l,r⟩ := pair_inter (two f hp nd hn s rate a) (two f hq nd hn s rate c)
  exact ⟨i,(audible l).1,(audible l).2,(audible r).2⟩

#print axioms both

end ThreeCubesResearch.Support
