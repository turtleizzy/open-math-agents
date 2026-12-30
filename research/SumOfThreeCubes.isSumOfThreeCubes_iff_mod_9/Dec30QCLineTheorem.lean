import Dec30QCLineLocal
import Dec30QCLineIff

/-! An exact mod-nine characterization of simultaneous local representation on the lines. -/
namespace ThreeCubesResearch.QC

namespace Line

open SumOfThreeCubes

def family (n : ℤ) : Prop :=
  ∃ e : ℤ, (e=1 ∨ e= -1) ∧ ∃ u : Bool,
  ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → ∀ l : ℕ,
    ∃ a b : ℤ, (l:ℤ)<a ∧ (l:ℤ)<b ∧ ∀ w : ℕ,
      ∃ M x y z : ℤ, (w:ℤ)<M ∧ localLine s (e*n) M (size a b) (real u a b) (imag u a b) x y z

theorem sign (n : ℤ) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ e : ℤ, (e=1 ∨ e= -1) ∧ ∃ u : Bool, fits u ((e*n:ℤ):ZMod 27).val := by
  have h₁ := ZMod.val_intCast (n:=27) n
  have h₂ := ZMod.val_intCast (n:=27) (-n)
  change ¬(n%9=4%9 ∨ n%9=5%9) at hn
  have h : fits false (n:ZMod 27).val ∨ fits true (n:ZMod 27).val ∨
      fits false ((-n:ℤ):ZMod 27).val ∨ fits true ((-n:ℤ):ZMod 27).val := by
    simp only [fits,Bool.false_eq_true,if_false,if_true]
    omega
  rcases h with h|h|h|h
  · exact ⟨1,Or.inl rfl,false,by rw [one_mul]; exact h⟩
  · exact ⟨1,Or.inl rfl,true,by rw [one_mul]; exact h⟩
  · exact ⟨-1,Or.inr rfl,false,by rw [neg_one_mul]; exact h⟩
  · exact ⟨-1,Or.inr rfl,true,by rw [neg_one_mul]; exact h⟩

theorem family_iff (n : ℤ) : family n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  constructor
  · rintro ⟨e,he,u,h⟩
    have hp (p : ℕ) (h : p ∈ ({3} : Finset ℕ)) : p.Prime := by
      rw [Finset.mem_singleton.mp h]
      decide
    obtain ⟨a,b,_,_,g⟩ := h {3} hp 0
    obtain ⟨M,x,y,z,_,_,_,_,r,_⟩ := g 0
    obtain ⟨j,_,f⟩ := r (fun _ => 2) (fun _ => e*n) (by intros; simp) 0
    let v := axis M (size a b) (real u a b) (imag u a b) x y z j
    have hv : (9:ℤ) ∣ e*n-v := f 3 (Finset.mem_singleton_self _)
    have hv' : IsSumOfThreeCubes v := by
      unfold v axis cub
      exact ⟨_,_,_,rfl⟩
    have h₉ := mod_9_of_isSumOfThreeCubes v hv'
    unfold Int.ModEq at h₉ ⊢
    rcases he with rfl|rfl <;> omega
  · intro hn
    obtain ⟨e,he,u,h⟩ := sign n hn
    exact ⟨e,he,u,fun _ hs l => local_lines hs h l⟩

#print axioms sign
#print axioms family_iff

end Line

end ThreeCubesResearch.QC
