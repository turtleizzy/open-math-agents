import Dec28XSShell

/-! Mark a color by a member with an arbitrarily large empty neighborhood. -/
namespace ThreeCubesResearch.XS.Sparse

open Finset

variable {ι : Type*} {S : Set ℕ} {r M D h s : ℕ} {l : List ℕ} {c : ℕ → ι}

def Lonely (S : Set ℕ) (M h : ℕ) : Prop :=
  h∈S ∧ ∀ x ∈ S, x≠h → x+M<h ∨ h+M<x

theorem Lonely.shrink (l : Lonely S M h) (d : D≤M) : Lonely S D h :=
  ⟨l.1,fun x hx ne => by have := l.2 x hx ne; omega⟩

def Marks (S : Set ℕ) (c : ℕ → ι) : Prop :=
  ∀ i M, ∃ h, M<h ∧ c h=i ∧ Lonely S M h

theorem Marks.pickable (mc : Marks S c) (D : ℕ) :
    Recurs {h | Lonely S D h} c := by
  intro i M
  obtain ⟨h,hp,e,l⟩ := mc i (max M D)
  exact ⟨h,l.shrink (le_max_right _ _),by omega,e⟩

theorem extract_pair (lonely : Lonely S (4*(s+D)) h) (ol : Over S l)
    (len : l.length ≤ r) (big : 4*(s+D)<h) (close : Close l 0 (h+s) D) (miss : h∉l) :
    ∃ x ∈ l, ∃ y ∈ l.erase x, x ∈ bin S (2*r) h ∧ y ∈ bin S (2*r) (h-x) := by
  unfold Close at close
  have p : 0<l.sum := by omega
  have q : h ≤ 2*l.sum := by omega
  obtain ⟨x,hx,le⟩ := some_large p len q
  have xu := sum_ge hx
  have gap : x+4*(s+D)<h :=
    (lonely.2 _ (ol x hx) (by intro e; exact miss (e ▸ hx))).resolve_right (by omega)
  have split := sum_split hx
  have q' : h-x ≤ 2*(l.erase x).sum := by omega
  have p' : 0<(l.erase x).sum := by omega
  obtain ⟨y,hy,le'⟩ := some_large p'
    (show (l.erase x).length≤r by rw [List.length_erase_of_mem hx]; omega) q'
  have yu := sum_ge hy
  exact ⟨x,hx,y,hy,in_bin.mpr ⟨ol x hx,by omega,le⟩,
    in_bin.mpr ⟨ol.remove x y hy,by omega,le'⟩⟩

noncomputable def shiftedObstacles (S : Set ℕ) (r h : ℕ) (B : Finset ℤ) : Finset ℤ :=
  (bin S (2*r) h).biUnion (fun x =>
    (bin S (2*r) (h-x)).image (fun y : ℕ => (x:ℤ)+y-h)) ∪
  B.biUnion (fun b => (bin S (2*r) ((h:ℤ)-b).natAbs).image (fun m : ℕ => b+m-h))

theorem Bounded.obstacles (g : Bounded S) {B : Finset ℤ} {K : ℕ}
    (hb : B.card ≤ K) (r h : ℕ) :
    (shiftedObstacles S r h B).card ≤ g.bound (2*r)*g.bound (2*r)+K*g.bound (2*r) := by
  unfold shiftedObstacles
  refine (card_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (card_biUnion_le_card_mul _ _ (g.bound (2*r)) ?_).trans
      (Nat.mul_le_mul_right _ (g.bin_card _ _))
    intro m _
    exact card_image_le.trans (g.bin_card _ _)
  · refine (card_biUnion_le_card_mul _ _ (g.bound (2*r)) ?_).trans
      (Nat.mul_le_mul_right _ hb)
    intro b _
    exact card_image_le.trans (g.bin_card _ _)

theorem mark_extend {w : List ℕ} {B : Finset ℤ}
    (lonely : Lonely S (4*(w.sum+D)) h) (big : 4*(w.sum+D)<h) (far : ∀ b∈B, Far h b)
    (ih : Isolated S D (shiftedObstacles S (w.length+1) h B) w) :
    Isolated S D B (h::w) := by
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|t
    · exact lonely.1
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
    obtain ⟨x,hx,y,hy,mx,my⟩ := extract_pair lonely ol len big close hl
    have e1 := (List.perm_cons_erase hx).length_eq
    have e2 := (List.perm_cons_erase hy).length_eq
    simp only [List.length_cons] at e1 e2
    apply False.elim
    apply ih.avoid _ ((ol.remove x).remove y) (by omega) ((x:ℤ)+y-h)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨x,mx,mem_image.mpr ⟨y,my,rfl⟩⟩)
    · unfold Close at *
      have := sum_split hx
      have := sum_split hy
      omega
  · intro l ol len b bm close
    rw [List.sum_cons] at close
    rw [List.length_cons] at len
    obtain ⟨x,hx,mx⟩ := single ol (le_of_lt len) (far b bm) big close
    have e1 := (List.perm_cons_erase hx).length_eq
    rw [List.length_cons] at e1
    apply ih.avoid _ (ol.remove x) (by omega) (b+x-h)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨b,bm,mem_image.mpr ⟨x,mx,rfl⟩⟩)
    · unfold Close at *
      have := sum_split hx
      omega

theorem Bounded.uniform (g : Bounded S) (hc : Marks S c)
    (w : List ι) (D K : ℕ) :
    ∃ R, ∀ B : Finset ℤ, B.card ≤ K →
      ∃ u : List ℕ, u.sum≤R ∧ u.map c=w ∧ Isolated S D B u := by
  induction w generalizing K with
  | nil =>
    refine ⟨0,fun B _ => ⟨[],le_rfl,rfl,?_⟩⟩
    exact ⟨by simp [Over],fun l _ hl _ => by simp at hl; simp [hl],by simp⟩
  | cons i w ih =>
    let a := g.bound (2*(w.length+1))
    obtain ⟨R,hr⟩ := ih (a*a+K*a)
    obtain ⟨T,ht⟩ := pick (hc.pickable (4*(R+D))) i (4*(R+D)) K
    refine ⟨T+R,?_⟩
    intro B hb
    obtain ⟨h,sh,big,small,hi,far⟩ := ht B hb
    obtain ⟨u,su,cu,iso⟩ := hr _ (g.obstacles hb (w.length+1) h)
    refine ⟨h::u,by rw [List.sum_cons]; omega,by simp [hi,cu],?_⟩
    rw [show w.length=u.length by rw [←cu,List.length_map]] at iso
    exact mark_extend (Lonely.shrink sh (by omega)) (by omega) far iso

theorem Bounded.isolate (g : Bounded S) (hc : Marks S c)
    (w : List ι) (D : ℕ) :
    ∃ u : List ℕ, u.map c=w ∧ Isolated S D ∅ u := by
  obtain ⟨_,h⟩ := g.uniform hc w D 0
  obtain ⟨u,_,e,i⟩ := h ∅ (by simp)
  exact ⟨u,e,i⟩

#print axioms Bounded.isolate
end ThreeCubesResearch.XS.Sparse
