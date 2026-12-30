import Dec30APPrefix

/-! An arbitrarily small tail error suffices to thin an infinite family of noncubes. -/
namespace ThreeCubesResearch.WT

open Finset CubeDetect Monitor AP
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {M C ε : ℝ} {U T : Finset ℤ} {E W : ℤ → ℝ} {p k j : ℕ} {m : ℤ}

def Labels (U : Finset ℤ) := ∀ m ∈ U, Noncube m

def Allow (E : ℤ → ℝ) (M : ℝ) := ∀ U : Finset ℤ, Labels U → ∑ x ∈ U, E x ≤ M

def Pos (E : ℤ → ℝ) := ∀ x, Noncube x → 0< E x

theorem almost (h : Allow E M) (v : 0<ε) :
    ∃ T : Finset ℤ, Labels T ∧ ∀ U : Finset ℤ, Labels U → T ⊆ U → ∑ x ∈ U \ T, E x ≤ ε := by
  let S := {a : ℝ | ∃ T : Finset ℤ, Labels T ∧ (∑ x ∈ T, E x)=a}
  have s : S.Nonempty := ⟨0,∅,by simp [Labels],by simp⟩
  have b : BddAbove S := ⟨M,by rintro _ ⟨T,t,rfl⟩; exact h T t⟩
  obtain ⟨a,⟨T,t,rfl⟩,q⟩ := exists_lt_of_lt_csSup s (sub_lt_self (sSup S) v)
  refine ⟨T,t,fun U r i => ?_⟩
  have l := le_csSup b (show (∑ x ∈ U, E x) ∈ S from ⟨U,r,rfl⟩)
  linarith only [l,q,sum_sdiff (f:=E) i]

def stays (p : ℕ) (E : ℤ → ℝ) (m : ℤ) : ℝ := if Local p m then E m else 0

theorem Pos.bounds (e : Pos E) (h : Noncube m) (p : ℕ) :
    0≤ stays p E m ∧ stays p E m≤ E m := by
  have v := (e _ h).le
  unfold stays
  split <;> simp [v]

theorem take (e : Pos E) (v : Labels T) (B : ℕ) :
    ∃ p : ℕ, Strong B p ∧ 3*(∑ x ∈ T, stays p E x)≤∑ x ∈ T, E x := by
  by_cases r : T.Nonempty
  · obtain ⟨p,b,_,t⟩ := weighted v (fun x u => e x (v x u)) r B
    exact ⟨p,b,t.le⟩
  obtain ⟨p,b,_⟩ := Monitor.extend B 0
  exact ⟨p,b,by simp [not_nonempty_iff_eq_empty.mp r]⟩

theorem trim (e : Pos E) (h : Allow E M) (v : 0<ε) (B : ℕ) :
    ∃ p : ℕ, Strong B p ∧ ∀ U : Finset ℤ, Labels U →
      3*(∑ x ∈ U, stays p E x)≤ M+3*ε := by
  obtain ⟨T,t,b⟩ := almost h v
  obtain ⟨p,u,k⟩ := take e t B
  refine ⟨p,u,fun U r => ?_⟩
  let V := T ∪ U
  have i : T ⊆ V := subset_union_left
  have a : Labels V := by
    intro x l
    rcases mem_union.mp l with y|y
    · exact t _ y
    exact r _ y
  have d := sum_le_sum_of_subset_of_nonneg (f:=stays p E)
    (show U ⊆ V from subset_union_right) (fun x j _ => (e.bounds (a _ j) p).1)
  have w : (∑ x ∈ V \ T, stays p E x) ≤ ε :=
    (sum_le_sum fun x j => (e.bounds (a _ (mem_sdiff.mp j).1) p).2).trans (b V a i)
  linarith only [d,w,k,h T t,sum_sdiff (f:=stays p E) i]

#print axioms trim
end

end ThreeCubesResearch.WT
