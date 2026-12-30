import Dec30PellGridRich

/-! One infinite set of split primes works for all finite prescriptions. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

namespace Seed
variable {s : Seed n P} {S T : Finset ℕ} {p : ℕ}

theorem infinite (s : Seed n P) :
    ∃ T : Set ℕ, T.Infinite ∧ ∀ S : Finset ℕ, (↑S : Set ℕ) ⊆ T → s.Rich S := by
  classical
  let A := {U : Finset ℕ // s.Rich U}
  have step (k : ℕ) (x : A) : ∃ y : A, x.1 ⊆ y.1 ∧ ∃ p ∈ y.1, k< p := by
    obtain ⟨p,l,v⟩ := x.2.extend k
    exact ⟨⟨_,v⟩,Finset.subset_insert _ _,p,Finset.mem_insert_self _ _,l⟩
  choose f i j using step
  let z : ℕ → A := Nat.rec (motive:=fun _ => A) ⟨∅,empty s⟩ f
  have mono : Monotone (fun k => (z k).1) := monotone_nat_of_le_succ (fun k => i k (z k))
  let T : Set ℕ := {p | ∃ k, p ∈ (z k).1}
  refine ⟨T,?_,?_⟩
  · intro v
    obtain ⟨B,b⟩ := v.bddAbove
    obtain ⟨p,h,l⟩ := j B (z B)
    exact l.not_ge (b (show p ∈ T from ⟨B+1,h⟩))
  intro V h
  have covers : ∃ k, V ⊆ (z k).1 := by
    induction V using Finset.induction_on with
    | empty => exact ⟨0,Finset.empty_subset _⟩
    | @insert p V d ih =>
      obtain ⟨k,hk⟩ := ih (fun x e => h (Finset.mem_insert_of_mem e))
      obtain ⟨l,hl⟩ := h (show p ∈ (↑(insert p V) : Set ℕ) from Finset.mem_insert_self _ _)
      exact ⟨max k l,Finset.insert_subset (mono (le_max_right _ _) hl)
        (hk.trans (mono (le_max_left _ _)))⟩
  obtain ⟨k,b⟩ := covers
  exact (z k).2.restrict b

#print axioms infinite
end Seed

end ThreeCubesResearch.PellGrid
