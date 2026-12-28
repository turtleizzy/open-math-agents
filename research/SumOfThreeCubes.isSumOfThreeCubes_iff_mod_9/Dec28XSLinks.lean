import Dec28XSShellIndependence

/-! Bounded displacement when adjacent exponents are joined. -/
namespace ThreeCubesResearch.XS.Sparse

open Finset

def Linked (S : Set ℕ) (B i j : ℕ) : Prop :=
  ∀ k, (i≤k ∧ k<j) ∨ (j≤k ∧ k< i) → ∃ x∈S, k<x ∧ x≤k+B

variable {S : Set ℕ} {B i j k : ℕ}

theorem Linked.refl (S : Set ℕ) (B i : ℕ) : Linked S B i i := fun _ h => by omega

theorem Linked.symm (h : Linked S B i j) : Linked S B j i := fun k hk => h k hk.symm

theorem Linked.trans (h : Linked S B i j) (e : Linked S B j k) : Linked S B i k := by
  intro m hm
  by_cases t : i≤m ∧ m<j ∨ j≤m ∧ m< i
  · exact h m t
  · exact e m (by omega)

theorem Linked.near (si : i∈S) (sj : j∈S) (a : i≤j+B) (b : j≤ i+B) :
    Linked S B i j := by
  intro k hk
  rcases hk with h|h
  · exact ⟨j,sj,by omega,by omega⟩
  · exact ⟨i,si,by omega,by omega⟩

theorem Bounded.reach (b : Bounded S) (B : ℕ) : ∃ R, ∀ i j, Linked S B i j → j≤ i+R := by
  obtain ⟨K,hK⟩ := b
  let D := (K+1)*(B+1)
  refine ⟨2*D,?_⟩
  intro i j h
  by_contra! gap
  let n := i+D
  have many (t : ℕ) : ∃ x, t≤K → x∈S ∧ n+t*(B+1)<x ∧ x≤n+t*(B+1)+B := by
    by_cases e : t≤K
    · have a := Nat.mul_le_mul_right (B+1) (Nat.succ_le_succ e)
      rw [Nat.succ_mul] at a
      change t*(B+1)+(B+1)≤D at a
      obtain ⟨x,hx,l,u⟩ := h (n+t*(B+1)) (Or.inl (by dsimp only [n]; omega))
      exact ⟨x,fun _ => ⟨hx,l,u⟩⟩
    · exact ⟨0,fun a => (e a).elim⟩
  choose v hv using many
  have inc {r t : ℕ} (rt : r<t) (tk : t≤K) : v r<v t := by
    have a := Nat.mul_le_mul_right (B+1) (show r+1≤t by omega)
    rw [Nat.succ_mul] at a
    have h1 := hv r (by omega)
    have h2 := hv t tk
    omega
  have card : (range (K+1)).card ≤ (box S n (2*n)).card := by
    apply card_le_card_of_injOn v
    · intro t ht
      have e : t≤K := Nat.le_of_lt_succ (mem_range.mp ht)
      obtain ⟨s,l,u⟩ := hv t e
      have a := Nat.mul_le_mul_right (B+1) (Nat.succ_le_succ e)
      rw [Nat.succ_mul] at a
      change t*(B+1)+(B+1)≤D at a
      exact in_box.mpr ⟨by omega,by dsimp only [n] at u ⊢; omega,s⟩
    · intro r hr t ht eq
      rw [mem_coe,mem_range] at hr ht
      rcases lt_trichotomy r t with h|h|h
      · exact ((inc h (by omega)).ne eq).elim
      · exact h
      · exact ((inc h (by omega)).ne eq.symm).elim
  rw [card_range] at card
  exact (Nat.not_succ_le_self K) (card.trans (hK n))

noncomputable def first (S : Set ℕ) (B i : ℕ) : ℕ := sInf {j | j∈S ∧ Linked S B j i}

theorem first_spec (hi : i∈S) : first S B i∈S ∧ Linked S B (first S B i) i :=
  Nat.sInf_mem (show {j | j∈S ∧ Linked S B j i}.Nonempty from ⟨i,hi,Linked.refl _ _ _⟩)

theorem first_le (hi : i∈S) : first S B i ≤ i :=
  Nat.sInf_le (s:={j | j∈S ∧ Linked S B j i}) ⟨hi,Linked.refl _ _ _⟩

theorem Linked.first_eq (h : Linked S B i j) : first S B i=first S B j := by
  unfold first
  apply congrArg sInf
  ext x
  exact ⟨fun e => ⟨e.1,Linked.trans e.2 h⟩,fun e => ⟨e.1,Linked.trans e.2 h.symm⟩⟩

#print axioms Bounded.reach
end ThreeCubesResearch.XS.Sparse
