import Dec29DyadicCountRow

/-! The count condition forces arbitrarily high powers. A uniform linear bound is sufficient. -/
namespace ThreeCubesResearch.DyadicCount

open Stride
open Finset

variable {T : ℕ → Vec} {p : ℕ}

theorem Many.deep (s : Many T p) (hp : p.Prime) (L r : ℕ) :
    ∃ (h K J : ℕ) (S : Finset ℕ), r≤ h ∧ 0< K ∧ L*p^h*K^2< S.card ∧
      ∀ i ∈ S, J≤ i ∧ i< J+(p^h)^2 ∧ Small T (p^h) K i := by
  let M := max L (p^r)
  obtain ⟨h,K,J,S,k,b,g⟩ := s M
  have w : S.card≤(p^h)^2 := by
    have c : S⊆Ico J (J+(p^h)^2) := fun i v => mem_Ico.mpr ⟨(g i v).1,(g i v).2.1⟩
    simpa using card_le_card c
  have a : r≤ h := by
    by_contra! e
    have u : p^h≤ M := (Nat.pow_le_pow_right hp.pos e.le).trans (le_max_right _ _)
    rw [sq] at w
    exact b.not_ge (w.trans ((Nat.mul_le_mul_right _ u).trans
      (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ k))))
  exact ⟨h,K,J,S,a,k,lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))) b,g⟩

theorem many_of_bound {C : ℕ} (hp : p.Prime) (c : 0< C)
    (x : ∀ h j : ℕ, Small T (p^h) C j) : Many T p := by
  intro L
  obtain ⟨h,b⟩ := pow_unbounded_of_one_lt (L*C^2) hp.one_lt
  refine ⟨h,C,0,range ((p^h)^2),c,?_,?_⟩
  · rw [card_range,mul_right_comm,sq (p^h)]
    exact Nat.mul_lt_mul_of_pos_right b (pow_pos hp.pos _)
  · intro j a
    rw [zero_add]
    exact ⟨Nat.zero_le _,mem_range.mp a,x _ _⟩

#print axioms Many.deep
#print axioms many_of_bound

end ThreeCubesResearch.DyadicCount
