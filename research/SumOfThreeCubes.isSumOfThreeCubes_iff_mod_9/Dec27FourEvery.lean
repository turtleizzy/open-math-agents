import Dec27FourScale

/-! All primes, on one and the same plane for each value of the parameter. -/
namespace ThreeCubesResearch.RaySufficiency.HesseLine
open ResidualPadic
variable {n j v : ℤ}

private theorem seven_table : ∀ a v : ZMod 7, a≠0 →
    let u := a*(1-(3*(a+2))^3*a)^3
    3*v=1+u → (∃ x : ZMod 7, x^3=a) ∨
      A u v≠0 ∧ m u v≠0 ∧ ∃ x y : ZMod 7,
      x^3+(-B u v*A u v^2)*y^3=m u v*a*A u v^2 ∧
      (3*x^2≠0 ∨ 3*(-B u v*A u v^2)*y^2≠0) := by decide

private theorem two : ∀ a : ZMod 2, ∃ b : ZMod 2, b^3=a := by decide
private theorem five : ∀ a : ZMod 5, ∃ b : ZMod 5, b^3=a := by decide

theorem at_seven [Fact (Nat.Prime 7)] (hn : (n:ZMod 7)≠0)
    (h : 3*v=1+dir n j) : Has ℤ_[7] n (dir n j) v := by
  have e := congrArg (Int.cast : ℤ → ZMod 7) h
  push_cast at e
  rw [dir_seven] at e
  rcases seven_table n v hn e with hc | ⟨ha,hm,hs⟩
  · exact by_root (by decide) hn hc _ _
  refine by_smooth ?_ ?_ ?_
  · unfold A
    push_cast
    rw [dir_seven]
    exact ha
  · unfold m
    push_cast
    rw [dir_seven]
    exact hm
  · unfold Smooth A B m
    push_cast
    rw [dir_seven]
    exact hs

def Everywhere (n u v : ℤ) := ∀ p : ℕ, ∀ [Fact p.Prime], Has ℤ_[p] n u v

theorem all_primes (hn : (n:ZMod 9)= -1 ∨ (n:ZMod 9)=2)
    (h : 3*v=1+dir n j) : Everywhere n (dir n j) v := by
  intro p inst
  by_cases h3 : p=3
  · subst p
    exact at_three hn (dir_nine n j) h
  by_cases h0 : (n:ZMod p)=0
  · exact multiple h3 h0 (scale_one h0 j) rfl h
  by_cases h2 : p=2
  · subst p
    exact by_root h3 h0 (two _) _ _
  by_cases h5 : p=5
  · subst p
    exact by_root h3 h0 (five _) _ _
  by_cases h7 : p=7
  · subst p
    exact at_seven h0 h
  have hp : 11≤p := by
    have := (Fact.out : p.Prime)
    by_contra! he
    interval_cases p <;> contradiction
  exact at_large hp h0 (scale_zero (j:=j)) rfl h

#print axioms all_primes
end ThreeCubesResearch.RaySufficiency.HesseLine
