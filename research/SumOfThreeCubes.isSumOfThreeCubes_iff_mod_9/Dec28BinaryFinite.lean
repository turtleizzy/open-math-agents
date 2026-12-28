import Dec28BinaryBase

/-! Two explicit residue classes suffice over each prime field and modulo nine. -/
namespace ThreeCubesResearch.BinaryRoot

/-- A nonzero scale and a third coordinate at a good prime. -/
def Pair {p : ℕ} (n a t : ZMod p) : Prop :=
  a≠0 ∧ (n=t^3-2*a^3 ∨ (n=t^3 ∧ p≠5))

instance {p : ℕ} (n a t : ZMod p) : Decidable (Pair n a t) := by
  unfold Pair
  infer_instance

theorem pair_finite (p : ℕ) (hp : p.Prime) (ht : p≠3) (n : ℤ) :
    ∃ a t : ZMod p, Pair (n:ZMod p) a t := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases small : p<11
  · have c : p=2 ∨ p=5 ∨ p=7 := by
      have hh : ∀ j : Fin 11, j.val.Prime → j.val≠3 → j.val=2 ∨ j.val=5 ∨ j.val=7 := by decide
      exact hh ⟨p,small⟩ hp ht
    rcases c with rfl|rfl|rfl
    · exact (by decide : ∀ s : ZMod 2, ∃ a t, Pair s a t) n
    · exact (by decide : ∀ s : ZMod 5, ∃ a t, Pair s a t) n
    · exact (by decide : ∀ s : ZMod 7, ∃ a t, Pair s a t) n
  by_cases he : ∃ t : ZMod p, (n:ZMod p)=t^3
  · obtain ⟨t,h⟩ := he
    exact ⟨1,t,one_ne_zero,Or.inr ⟨h,by omega⟩⟩
  have hn : (n:ZMod p)≠0 := fun h => he ⟨0,by simpa using h⟩
  have h2 : ((-2:ℤ):ZMod p)≠0 := by
    have a := ResidualPadic.prime_ne_zero (p:=p) Nat.prime_two (by omega)
    simpa using a
  obtain ⟨t,a,e,_⟩ := ResidualPadic.regular (by omega : 11≤p) h2 hn
  push_cast at e
  refine ⟨a,t,?_,Or.inl ?_⟩
  · rintro rfl
    exact he ⟨t,by simpa using e.symm⟩
  · linear_combination -e

def Three (n a t : ℤ) : Prop :=
  ¬3∣a ∧ ((9∣n ∧ n ≡ t^3+a^3 [ZMOD 9]) ∨
           (¬9∣n ∧ n ≡ t^3-2*a^3 [ZMOD 9]))

theorem pair_three {n : ℤ} (h : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ a t : ℤ, Three n a t := by
  unfold Int.ModEq at h
  unfold Three Int.ModEq
  have e : n%9=0 ∨ n%9=1 ∨ n%9=2 ∨ n%9=3 ∨ n%9=6 ∨ n%9=7 ∨ n%9=8 := by omega
  rcases e with e|e|e|e|e|e|e
  · exact ⟨1,-1,by norm_num;omega⟩
  · exact ⟨-1,-1,by norm_num;omega⟩
  · exact ⟨-1,0,by norm_num;omega⟩
  · exact ⟨-1,1,by norm_num;omega⟩
  · exact ⟨1,-1,by norm_num;omega⟩
  · exact ⟨1,0,by norm_num;omega⟩
  · exact ⟨1,1,by norm_num;omega⟩

end ThreeCubesResearch.BinaryRoot
