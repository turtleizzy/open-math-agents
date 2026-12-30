import Dec30QCKitRad

/-! Choosing a finite set of pairwise coprime exceptional products. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {ι : Type} [Fintype ι]

theorem pack (P : ι → ℕ → Prop)
    (choose : ∀ i M, 0 < M → ∃ d, 0 < d ∧ M.Coprime d ∧ P i d) :
    ∃ d : ι → ℕ, (∀ i, P i (d i)) ∧ Pairwise (fun i j => (d i).Coprime (d j)) := by
  classical
  have build (s : Finset ι) :
      ∃ d : ι → ℕ, (∀ i ∈ s, 0 < d i ∧ P i (d i)) ∧
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (d i).Coprime (d j) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp,by simp⟩
    | @insert a s e ih =>
      obtain ⟨d,hd,z⟩ := ih
      obtain ⟨m,hm,cp,f⟩ := choose a (∏ i ∈ s, d i)
        (Finset.prod_pos (fun i hi => (hd i hi).1))
      have u (i : ι) (hi : i ∈ s) : i ≠ a := by rintro rfl;exact e hi
      let g := Function.update d a m
      have val (i) (hi : i ∈ s) : g i=d i := Function.update_of_ne (u i hi) _ _
      have v : g a=m := Function.update_self _ _ _
      have c (i) (hi : i ∈ s) : (g i).Coprime (g a) := by
        rw [val i hi,v]
        exact Nat.coprime_prod_left_iff.mp cp i hi
      refine ⟨g,?_,?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|h
        · rw [v];exact ⟨hm,f⟩
        rw [val _ h]
        exact hd _ h
      intro i hi j hj ne
      rcases Finset.mem_insert.mp hi with rfl|h
      · exact (c j ((Finset.mem_insert.mp hj).resolve_left ne.symm)).symm
      rcases Finset.mem_insert.mp hj with rfl|l
      · exact c i h
      rw [val _ h,val _ l]
      exact z _ h _ l ne
  obtain ⟨d,hd,z⟩ := build Finset.univ
  exact ⟨d,fun i => (hd _ (Finset.mem_univ i)).2,fun i j => z i (Finset.mem_univ _) j
    (Finset.mem_univ _)⟩

theorem avoid (d : ι → ℕ) (h : Pairwise (fun i j => (d i).Coprime (d j)))
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (l : s.card < Fintype.card ι) :
    ∃ i, ∀ p ∈ s, ¬p ∣ d i := by
  by_contra! f
  choose p hp g using f
  let a (i : ι) : ↥s := ⟨p i,hp i⟩
  have u : Function.Injective a := by
    intro i j e
    have z : p i=p j := congrArg Subtype.val e
    by_contra ne
    exact ((hs _ (hp i)).coprime_iff_not_dvd.mp ((h ne).of_dvd_left (g i)))
      (z.symm ▸ g j)
  have t := Fintype.card_le_of_injective a u
  rw [Fintype.card_coe] at t
  exact l.not_ge t

#print axioms pack
#print axioms avoid

end Kit

end ThreeCubesResearch.QC
