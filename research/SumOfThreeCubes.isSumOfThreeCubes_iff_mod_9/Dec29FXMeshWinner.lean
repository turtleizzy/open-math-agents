import Dec29FXMeshCharts

/-! Assemble the common affine label and obtain many local primes agreeing
to high precision with one rational triple. -/
namespace ThreeCubesResearch.MeshSharp
open Stride XS MeshContact MeshIncidence Finset

variable {S : Finset ℕ} {n : ℤ} {M Q t J : ℕ} {T : ℕ → Vec}
  {A : Finset ↥S} {P D : Finset (Coord ↥S)}

theorem chart_order (fam : Family n (factor n M) T) (ps : PrimeSet S n M)
    (size : Sized T (factor n M) J)
    (hn : n ≠ 0) (pm : 0 < M) (ht : 2 ≤ t) (tm : M^8 ≤ t) (jt : J ≤ t) :
    OrderedLabels (chart (S := S) T (t^234)) (fun v => rank v.val)
      (resolution (t^234)) := by
  refine ⟨fun _ => rank_bound _,?_⟩
  intro A len P D h inc ne
  obtain ⟨_,⟨u⟩⟩ := chart_slice fam ps size hn pm ht tm jt len (h.restrict inc) ne
  obtain ⟨pr,⟨v⟩⟩ := chart_slice fam ps size hn pm ht tm jt len h (ne.mono inc)
  exact (u.toModel.nested v.toModel (chart_mono inc) pr).imp_left Subtype.ext

theorem primesOf.inj : Function.Injective (primesOf (S := S)) :=
  image_injective Subtype.val_injective

theorem primesOf.pair {G : Finset (Finset ↥S)}
    (d : (G : Set (Finset ↥S)).PairwiseDisjoint id) :
    (↑(G.image primesOf) : Set (Finset ℕ)).PairwiseDisjoint id := by
  apply pairwiseDisjoint_iff.mpr
  intro A ha B hb e
  obtain ⟨U,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hb
  obtain ⟨p,hp⟩ := e
  obtain ⟨l,r⟩ := mem_inter.mp hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp l
  obtain ⟨y,hy,xy⟩ := mem_image.mp r
  have same : y=x := Subtype.ext xy
  exact congrArg primesOf (pairwiseDisjoint_iff.mp d hu hv
    ⟨x,mem_inter.mpr ⟨hx,same ▸ hy⟩⟩)

theorem chart_common (fam : Family n (factor n M) T) (ps : PrimeSet S n M)
    (size : Sized T (factor n M) J) (len : 200 ≤ S.card)
    (hn : n ≠ 0) (pm : 0 < M) (ht : 2 ≤ t) (tm : M^8 ≤ t) (jt : J ≤ t) :
    ∃ L, proper L ∧ Nonempty (Common T n t S L) := by
  classical
  let s := (S.card+8)/9
  have nn : 9*(s-1) < Fintype.card ↥S := by
    rw [Fintype.card_coe]
    unfold s
    omega
  let _ : Fintype (Label T (t^234)) := (Set.finite_range (selection T (t^234))).fintype
  obtain ⟨v,G,num,pair,ok⟩ := overlap_labels _
    (chart_order fam ps size hn pm ht tm jt) (resolution_pos (level_large ht)) nn
  have c : S.card ≤ 9*G.card := by unfold s at num; omega
  have good (A) (ha : A ∈ G) :
      proper v.val ∧ Nonempty (Slice T n t (primesOf A) v.val) := by
    obtain ⟨ln,E,ne,p,ev⟩ := ok A ha
    rw [← ev]
    exact chart_slice fam ps size hn pm ht tm jt (by omega) p ne
  obtain ⟨X,hx⟩ := card_pos.mp (show 0 < G.card by omega)
  refine ⟨v.val,(good X hx).1,⟨⟨G.image primesOf,?_,?_,primesOf.pair pair,?_,?_⟩⟩⟩
  · intro A ha
    obtain ⟨B,_,rfl⟩ := mem_image.mp ha
    exact primesOf.subset B
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    exact card_image_le.trans (ok B hb).1
  · rw [card_image_of_injective _ primesOf.inj]
    exact c
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    exact (good B hb).2

theorem chart_winner (fam : Family n (factor n M) T) (ps : PrimeSet S n M)
    (size : Sized T (factor n M) J) (len : 200 ≤ S.card)
    (hn : ¬ Represented n) (ht : 100 ≤ t) (tm : M^8 ≤ t)
    (jt : J ≤ t) (nt : |n| ≤ (t:ℤ)) : Winner T S t := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
  have pm : 0 < M := (ps _ hp).1.pos.trans_le (ps _ hp).2.1
  obtain ⟨L,pr,⟨u⟩⟩ := chart_common fam ps size len (nz_of_absent hn) pm (by omega) tm jt
  exact u.winner fam ps len hn ht ((Nat.pow_le_pow_right pm (by decide : (2:ℕ) ≤ 8)).trans tm)
    nt pr

#print axioms chart_order
#print axioms primesOf.pair
#print axioms chart_common
#print axioms chart_winner

end ThreeCubesResearch.MeshSharp
