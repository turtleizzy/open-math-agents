import Mathlib

namespace A167485
open Finset

private lemma separate_pairs (P : Finset ℕ) (d K : ℕ) (hd : 0 < d)
    (hc : 2*K ≤ (P.filter fun p => p+d ∈ P).card) :
    ∃ B : Finset ℕ, B.card = K ∧ B ⊆ P ∧ (B.image (· + d)) ⊆ P ∧
      Disjoint B (B.image (· + d)) := by
  classical
  let C := P.filter fun p => p+d ∈ P
  let E := C.filter fun p => p/d % 2 = 0
  let O := C.filter fun p => ¬p/d % 2 = 0
  have hEO : E.card + O.card = C.card := by
    simpa [E,O] using (Finset.card_filter_add_card_filter_not
      (s:=C) (p:=fun p => p/d%2=0))
  have pick (S : Finset ℕ) (hS : S ⊆ C) (hc' : K ≤ S.card)
      (same : ∀ p ∈ S, ∀ q ∈ S, p/d%2=q/d%2) :
      ∃ B : Finset ℕ, B.card = K ∧ B ⊆ P ∧ (B.image (· + d)) ⊆ P ∧
        Disjoint B (B.image (· + d)) := by
    obtain ⟨B,hB,hnum⟩ := Finset.exists_subset_card_eq hc'
    have hb (p : ℕ) (hp : p ∈ B) := Finset.mem_filter.mp (hS (hB hp))
    refine ⟨B,hnum,fun p hp => (hb p hp).1,?_,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact (hb q hq).2
    · rw [Finset.disjoint_left]
      intro y hy him
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp him
      have hz := same q (hB hq) (q+d) (hB hy)
      rw [Nat.add_div_right _ hd] at hz
      omega
  change 2*K ≤ C.card at hc
  by_cases he : K ≤ E.card
  · exact pick E (filter_subset _ _) he (by
      intro p hp q hq
      exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · apply pick O (filter_subset _ _) (by omega)
    intro p hp q hq
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    omega

theorem small_gaps (P : Finset ℕ) (X h : ℕ) (hPX : ∀ p ∈ P, p ≤ X)
    (hX : 2^h = X) (hh : 128 ≤ h) (hP : X ≤ 4*h*P.card) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 32*h ∧ ∃ B : Finset ℕ,
      B.card = X/(1024*h^2) ∧ B ⊆ P ∧ (B.image (· + d)) ⊆ P ∧
        Disjoint B (B.image (· + d)) := by
  classical
  let W := 32*h
  let K := X/(1024*h^2)
  have hW : 0 < W := by dsimp [W]; omega
  have hWX : W ≤ X := by
    dsimp [W]
    rw [← hX]
    clear hX hP hPX K W hW
    induction h, hh using Nat.le_induction with
    | base => decide
    | succ h hh ih => rw [pow_succ]; omega
  let D := Finset.Icc 1 W
  let C := fun d : ℕ => P.filter fun p => p+d ∈ P
  let S := P.filter fun p => ∀ d ∈ D, p+d ∉ P
  have near {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hlt : x < y)
      (heq : x/W = y/W) : False := by
    have h1 := Nat.div_add_mod x W
    have h2 := Nat.div_add_mod y W
    have h3 := Nat.mod_lt x hW
    have h4 := Nat.mod_lt y hW
    rw [← heq] at h2
    have hd : y-x ∈ D := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    apply (Finset.mem_filter.mp hx).2 (y-x) hd
    simpa [Nat.add_sub_of_le hlt.le] using (Finset.mem_filter.mp hy).1
  have hS : S.card ≤ X/W+1 := by
    calc
      S.card ≤ (Finset.range (X/W+1)).card := by
        apply Finset.card_le_card_of_injOn (fun x => x/W)
        · intro x hx
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hPX x (mem_filter.mp hx).1)))
        · intro x hx y hy heq
          rcases lt_trichotomy x y with h|h|h
          · exact (near hx hy h heq).elim
          · exact h
          · exact (near hy hx h heq.symm).elim
      _ = _ := Finset.card_range _
  have cover : P ⊆ S ∪ D.biUnion C := by
    intro p hp
    by_cases hnone : ∀ d ∈ D, p+d ∉ P
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hnone⟩)
    · push Not at hnone
      obtain ⟨d,hd,hpos⟩ := hnone
      exact mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨hp,hpos⟩⟩)
  have hD : D.card = W := by simp [D,Nat.card_Icc]
  suffices hgood : ∃ d ∈ D, 2*K ≤ (C d).card by
    obtain ⟨d,hd,hc⟩ := hgood
    have hd' := mem_Icc.mp hd
    exact ⟨d,hd'.1,hd'.2,separate_pairs P d K hd'.1 hc⟩
  by_contra! hall
  have hcard : P.card ≤ X/W+1+W*(2*K) := calc
    _ ≤ (S ∪ D.biUnion C).card := card_le_card cover
    _ ≤ S.card + (D.biUnion C).card := card_union_le _ _
    _ ≤ (X/W+1) + ∑ d ∈ D, (C d).card := Nat.add_le_add hS (card_biUnion_le ..)
    _ ≤ (X/W+1) + ∑ _d ∈ D, (2*K) := Nat.add_le_add_left (sum_le_sum fun i hi => (hall i hi).le) _
    _ = _ := by simp [hD]
  have hquad : W^2*K ≤ X := by
    dsimp [W,K]
    rw [show (32*h)^2=1024*h^2 by ring, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hmul := Nat.mul_le_mul_left W hcard
  have hdiv := Nat.div_mul_le_self X W
  have hmass : 8*X ≤ W*P.card := by dsimp [W]; nlinarith
  nlinarith
end A167485
