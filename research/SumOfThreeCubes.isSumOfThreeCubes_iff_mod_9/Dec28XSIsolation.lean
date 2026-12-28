import Dec28XSExtract

/-! An isolated sum of prescribed colors, to any prescribed finite precision. -/
namespace ThreeCubesResearch.XS.Sparse

open Finset

variable {ι : Type*} {S : Set ℕ} {C D r h R s : ℕ} {l : List ℕ} {b : ℤ}

noncomputable def obstacles (S : Set ℕ) (C r h : ℕ) (B : Finset ℤ) : Finset ℤ :=
  let M := bin S (2*C*r) h
  (M ×ˢ M).image (fun p => (p.1:ℤ)+p.2-h) ∪
  B.biUnion (fun b => (bin S (2*r) ((h:ℤ)-b).natAbs).image (fun m : ℕ => b+m-h))

def budget (C r K : ℕ) : ℕ :=
  (2*C*(2*C*r)+1)*(2*C*(2*C*r)+1) + K*(2*C*(2*r)+1)

theorem Gap.budget (g : Gap S C) {B : Finset ℤ} {K : ℕ} (hb : B.card ≤ K) (r h : ℕ) :
    (obstacles S C r h B).card ≤ Sparse.budget C r K := by
  unfold obstacles Sparse.budget
  refine (card_union_le _ _).trans (add_le_add ?_ ?_)
  · refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul (g.bin_card _ _) (g.bin_card _ _)
  · refine (card_biUnion_le_card_mul _ _ (2*C*(2*r)+1) ?_).trans
      (Nat.mul_le_mul_right _ hb)
    intro b _
    exact card_image_le.trans (g.bin_card _ _)

structure Isolated (S : Set ℕ) (D : ℕ) (B : Finset ℤ) (u : List ℕ) : Prop where
  over : Over S u
  unique : ∀ l, Over S l → l.length ≤ u.length → Close l 0 u.sum D → l.Perm u
  avoid : ∀ l, Over S l → l.length < u.length → ∀ b∈B, ¬Close l b u.sum D

theorem extend {w : List ℕ} {B : Finset ℤ} (g : Gap S C) (sh : h∈S)
    (big : 4*C*(w.sum+D)<h) (far : ∀ b∈B, Far h b)
    (ih : Isolated S D (obstacles S C (w.length+1) h B) w) :
    Isolated S D B (h::w) := by
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|t
    · exact sh
    · exact ih.over x t
  · intro l ol len close
    rw [List.sum_cons] at close
    rw [List.length_cons] at len
    by_cases hl : h∈l
    · apply (List.perm_cons_erase hl).trans
      apply List.Perm.cons
      apply ih.unique _ (ol.remove _)
      · rw [List.length_erase_of_mem hl]; omega
      · unfold Close at *
        have := sum_split hl
        omega
    obtain ⟨x,hx,y,hy,mx,my⟩ := double g sh ol len big close hl
    have e1 := (List.perm_cons_erase hx).length_eq
    have e2 := (List.perm_cons_erase hy).length_eq
    simp only [List.length_cons] at e1 e2
    apply False.elim
    apply ih.avoid _ ((ol.remove x).remove y) (by omega) ((x:ℤ)+y-h)
    · exact mem_union_left _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mx,my⟩,rfl⟩)
    · unfold Close at *
      have := sum_split hx
      have := sum_split hy
      omega
  · intro l ol len b bm close
    rw [List.sum_cons] at close
    rw [List.length_cons] at len
    have hbig : 4*(w.sum+D)<h := by nlinarith [g.pos]
    obtain ⟨x,hx,mx⟩ := single ol (le_of_lt len) (far b bm) hbig close
    have e1 := (List.perm_cons_erase hx).length_eq
    rw [List.length_cons] at e1
    apply ih.avoid _ (ol.remove x) (by omega) (b+x-h)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨b,bm,mem_image.mpr ⟨x,mx,rfl⟩⟩)
    · unfold Close at *
      have := sum_split hx
      omega

theorem uniform {c : ℕ → ι} (g : Gap S C) (hc : Recurs S c)
    (w : List ι) (D K : ℕ) :
    ∃ R, ∀ B : Finset ℤ, B.card ≤ K →
      ∃ u : List ℕ, u.sum≤R ∧ u.map c=w ∧ Isolated S D B u := by
  induction w generalizing K with
  | nil =>
    refine ⟨0,fun B _ => ⟨[],le_rfl,rfl,?_⟩⟩
    exact ⟨by simp [Over],fun l _ hl _ => by simp at hl; simp [hl],by simp⟩
  | cons i w ih =>
    obtain ⟨R,hr⟩ := ih (budget C (w.length+1) K)
    obtain ⟨T,ht⟩ := pick hc i (4*C*(R+D)) K
    refine ⟨T+R,?_⟩
    intro B hb
    obtain ⟨h,sh,big,small,hi,far⟩ := ht B hb
    obtain ⟨u,su,cu,iso⟩ := hr _ (g.budget hb (w.length+1) h)
    refine ⟨h::u,by rw [List.sum_cons]; omega,by simp [hi,cu],?_⟩
    rw [show w.length=u.length by rw [←cu,List.length_map]] at iso
    exact extend g sh ((Nat.mul_le_mul_left (4*C) (Nat.add_le_add_right su D)).trans_lt big) far iso

theorem isolate {c : ℕ → ι} (g : Gap S C) (hc : Recurs S c)
    (w : List ι) (D : ℕ) :
    ∃ u : List ℕ, u.map c=w ∧ Isolated S D ∅ u := by
  obtain ⟨_,h⟩ := uniform g hc w D 0
  obtain ⟨u,_,e,i⟩ := h ∅ (by simp)
  exact ⟨u,e,i⟩

#print axioms isolate
end ThreeCubesResearch.XS.Sparse
