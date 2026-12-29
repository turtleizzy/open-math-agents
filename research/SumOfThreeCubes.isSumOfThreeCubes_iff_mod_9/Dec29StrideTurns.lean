import Dec29StrideLinear

/-! The last change of direction in an interval with at least two independent steps. -/
namespace ThreeCubesResearch.Stride

variable {s : Path} {J L i j k : ℕ} {n : ℤ}

theorem first_after {P : ℕ → Prop} (lt : i≤ j) (e : P j) :
    ∃ l, i ≤ l ∧ l ≤ j ∧ P l ∧ ∀ t, i ≤ t → t < l → ¬ P t := by
  classical
  have h : ∃ u, i≤ u ∧ P u := ⟨j,lt,e⟩
  exact ⟨Nat.find h,(Nat.find_spec h).1,Nat.find_min' h ⟨lt,e⟩,(Nat.find_spec h).2,
    fun _ ht g d => Nat.find_min h g ⟨ht,d⟩⟩

theorem last_turn (lo : L≤ i) (hi : L≤ j) (ik : i< k) (jk : j< k)
    (e : cross (s.step i) (s.step j)≠0) :
    ∃ a b, L ≤ a ∧ a < b ∧ b < k ∧ cross (s.step a) (s.step b)≠0 ∧
      (∀ t, a < t → t < b → s.step t=0) ∧
      (∀ t, b ≤ t → t < k → cross (s.step t) (s.step b)=0) := by
  obtain ⟨l,jl,lk,ne,endL⟩ :=
    last_before (P:=fun t => s.step t≠0) jk (cross_ne_right e)
  have h : ∃ a, L ≤ a ∧ a < l ∧ cross (s.step a) (s.step l)≠0 := by
    by_cases h₁ : cross (s.step i) (s.step l)=0
    · have g : cross (s.step j) (s.step l)≠0 :=
        fun z => e (parallel_trans h₁ z ne)
      exact ⟨j,hi,jl.lt_of_ne (by rintro rfl;exact g (cross_id _)),g⟩
    have q : s.step i ≠ 0 := fun d => h₁ (by rw [d,cross_zero])
    have il : i≤ l := le_of_not_gt (fun d => endL _ d ik q)
    exact ⟨i,lo,il.lt_of_ne (by rintro rfl;exact h₁ (cross_id _)),h₁⟩
  obtain ⟨r,lr,rl,w⟩ := h
  obtain ⟨a,ra,al,turn,endA⟩ :=
    last_before (P:=fun t => cross (s.step t) (s.step l)≠0) rl w
  obtain ⟨b,ab,bl,nb,startB⟩ :=
    first_after (P:=fun t => s.step t≠0) al ne
  have common (t : ℕ) (at' : a< t) (tk : t< k) : cross (s.step t) (s.step l)=0 := by
    rcases lt_trichotomy t l with u | u | u
    · exact not_not.mp (endA t at' u)
    · rw [u,cross_id]
    · rw [not_not.mp (endL t u tk),cross_zero]
  have u := common b ab (by omega)
  refine ⟨a,b,by omega,ab,by omega,?_,fun t ta tb => not_not.mp (startB t ta tb),?_⟩
  · exact fun q => turn (parallel_trans q (swap_zero u) nb)
  exact fun t bt tk => parallel_trans (common t (by omega) tk) u ne

#print axioms first_after
#print axioms last_turn

end ThreeCubesResearch.Stride
