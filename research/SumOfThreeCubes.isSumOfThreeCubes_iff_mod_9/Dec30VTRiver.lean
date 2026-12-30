import Dec30VTStream

/-! Every Pell walk has an arithmetic progression of passing rows for each sufficiently
late block. One bound for the shared prime product suffices for recovery. -/
namespace ThreeCubesResearch.VT.Log

open Monitor PellGrid NX.Toric WT Menu Index

set_option maxHeartbeats 2200000

variable {f : ℕ → ℕ} {n a b c d : ℤ} {k t : ℕ}

theorem either (r : Track f) (q : Row n a b c d) (p : Primitive a b c)
    (e : d≠0) (h : Matches f k t a b) :
    Cubes a b c ∨ ∀ u : ℕ, (3^t)^(3*u) ≤ rate u k (weight a b c d) := by
  refine or_iff_not_imp_left.mpr fun z u => le_of_not_gt ?_
  exact fun l => z (q.ratio e p (small r q e h l))

theorem flows (B : ℕ) :
    ∃ f : ℕ → ℕ, f 0=B ∧ Track f ∧ Universal f ∧
    (∀ n : ℤ, Reach f n ↔ NX.Toric.Good n) ∧
    ∀ (n : ℤ) (P : Test) (s : Seed n P) (k : ℕ), Monitor.bound s ≤ f k →
      ∀ t : ℕ, ∃ a M : ℕ, 0<M ∧ ∀ j : ℕ, let g := point s (a+M*j)
        Matches f k t g.a g.b ∧
        (Cubes g.a g.b g.c ∨ ∀ u : ℕ, (3^t)^(3*u) ≤ rate u k (weight g.a g.b g.c g.d)) := by
  obtain ⟨f,y,r⟩ := construct B
  refine ⟨f,y,r,universal r,fun _ => reach_iff r,?_⟩
  intro n P s k h t
  obtain ⟨a,M,u,v⟩ := progress s (universal r) h t
  refine ⟨a,M,u,?_⟩
  intro j g
  have w : Matches f k t g.a g.b := by
    intro i l
    obtain ⟨z,w,e,_⟩ := v j i l
    exact ⟨z,w,e⟩
  exact ⟨w,either r g.mixed.row g.mixed.pr g.mixed.dn w⟩

#print axioms construct
#print axioms interval
#print axioms all_windows
#print axioms weight_bound
#print axioms upper
#print axioms small
#print axioms either
#print axioms flows
#print axioms signed
#print axioms remaining

end ThreeCubesResearch.VT.Log
