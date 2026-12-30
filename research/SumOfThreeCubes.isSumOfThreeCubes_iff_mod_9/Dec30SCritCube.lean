import Dec30SCritSwitch

/-! One complete finite step of the sharp gap-tail argument on a
Boolean cube of prime exponents. -/
namespace ThreeCubesResearch.SCrit
open Stride FX.Mesh Finset _root_.ThreeCubesResearch.SCrit.Count
open scoped Classical

variable {P : Vec} {m g H : ℤ} {S x t : Bits} {b : Sizes}

theorem sub_remove (h : x ⊆ S) (t : Bits) : x \ t ⊆ S :=
  fun _ hp => h (mem_sdiff.mp hp).1

theorem disjoint_remove (x t : Bits) : Disjoint (x \ t) t :=
  disjoint_left.mpr fun _ hp => (mem_sdiff.mp hp).2

theorem Frame.left (a : Frame P m S b g H) :
    Protocol b S (leftSide P m S g) (tail P m S H) (label P m g S) := by
  refine ⟨fun x h => (mem_left.mp h).1,fun x _ => filter_subset _ _,?_,?_,?_⟩
  · intro x hx t ht k
    obtain ⟨e,f⟩ := mem_left.mp hx
    have sub : t ⊆ x := fun p hp => (mem_sdiff.mp (ht hp)).1
    have d := sub_remove e t
    refine mem_tail.mpr ⟨d,a.ray_weak d (sub.trans e) (disjoint_remove x t) k
      (u:=pick (Ray P (modulus m x)) g) ?_ ?_⟩
    · rw [sdiff_union_of_subset sub]; exact f
    · intro p hp h
      exact (mem_sdiff.mp (ht hp)).2 (mem_filter.mpr ⟨e (sub hp),h⟩)
  · intro x hx t ht k
    obtain ⟨e,f⟩ := mem_left.mp hx
    have sub : t ⊆ S := fun p hp => (mem_filter.mp (mem_sdiff.mp (ht hp)).1).1
    have dis : Disjoint x t := disjoint_left.mpr fun p px pt =>
      (mem_sdiff.mp (ht pt)).2 px
    exact mem_tail.mpr ⟨union_subset e sub,a.ray_strong e sub dis k f
      (fun p hp => (mem_filter.mp (mem_sdiff.mp (ht hp)).1).2)⟩
  · intro x hx t ht k
    obtain ⟨e,f⟩ := mem_left.mp hx
    have sub : t ⊆ x := fun p hp => (mem_inter.mp (ht hp)).1
    have l := a.ray_retain (sub_remove e t) (sub.trans e) (disjoint_remove x t) k
    rw [sdiff_union_of_subset sub] at l
    exact l f

theorem complement_remove (h : x ⊆ S) (t0 : t ⊆ x) :
    S \ (x \ t) = (S \ x) ∪ t := by
  ext i
  have a : i ∈ t → i ∈ S := fun hi => h (t0 hi)
  simp only [mem_sdiff,mem_union]
  tauto

theorem complement_insert (h : t ⊆ S) (d : Disjoint x t) :
    (S \ (x ∪ t)) ∪ t = S \ x := by
  ext i
  have a : i ∈ t → i ∈ S := fun hi => h hi
  have e : i ∈ t → i ∉ x := fun hi => disjoint_left.mp d.symm hi
  simp only [mem_sdiff,mem_union]
  tauto

theorem Frame.right (a : Frame P m S b g H) :
    Protocol b S (rightSide P m S g) (rightTail P m S H)
      (fun x => dualLabel P m g S (S \ x)) := by
  refine ⟨fun x h => (mem_right.mp h).1,fun x _ => filter_subset _ _,?_,?_,?_⟩
  · intro x hx t ht k
    obtain ⟨e,f⟩ := mem_right.mp hx
    have sub : t ⊆ x := fun p hp => (mem_sdiff.mp (ht hp)).1
    have dis : Disjoint (S \ x) t := disjoint_left.mpr fun p px pt =>
      (mem_sdiff.mp px).2 (sub pt)
    refine mem_right_tail.mpr ⟨sub_remove e t,?_⟩
    rw [complement_remove e sub]
    apply a.tan_weak (sub_remove (Subset.refl _) _) (sub.trans e) dis k f
    intro p hp
    by_contra n
    exact (mem_sdiff.mp (ht hp)).2 (mem_filter.mpr ⟨e (sub hp),n⟩)
  · intro x hx t ht k
    obtain ⟨e,f⟩ := mem_right.mp hx
    have sub : t ⊆ S := fun p hp => (mem_filter.mp (mem_sdiff.mp (ht hp)).1).1
    have d : Disjoint x t := disjoint_left.mpr fun p px pt => (mem_sdiff.mp (ht pt)).2 px
    have dis : Disjoint (S \ (x ∪ t)) t := disjoint_left.mpr fun p px pt =>
      (mem_sdiff.mp px).2 (mem_union_right _ pt)
    refine mem_right_tail.mpr ⟨union_subset e sub,a.tan_strong sub dis k
      (u:=pick (Tan P (modulus m (S \ x))) g) ?_ ?_⟩
    · rw [complement_insert sub d]; exact f
    · exact fun p hp => (mem_filter.mp (mem_sdiff.mp (ht hp)).1).2
  · intro x hx t ht k
    obtain ⟨e,f⟩ := mem_right.mp hx
    have sub : t ⊆ x := fun p hp => (mem_inter.mp (ht hp)).1
    have dis : Disjoint (S \ x) t := disjoint_left.mpr fun p px pt =>
      (mem_sdiff.mp px).2 (sub pt)
    rw [complement_remove e sub]
    exact a.tan_retain (sub_remove (Subset.refl _) _) (sub.trans e) dis k f

theorem complement_bound {X Y : Region} (h : ∀ x ∈ X, x ⊆ S ∧ S \ x ∈ Y) :
    #X ≤ #Y := by
  apply card_le_card_of_injOn (fun x => S \ x) (fun x hx => (h x hx).2)
  intro x hx y hy eq
  change S \ x = S \ y at eq
  rw [← Finset.sdiff_sdiff_eq_self (h x hx).1,← Finset.sdiff_sdiff_eq_self (h y hy).1,eq]

theorem tail_union (P : Vec) (m : ℤ) (S : Bits) (g : ℤ) :
    #(tail P m S g) ≤ #(leftSide P m S g) + #(rightSide P m S g) := by
  have a : tail P m S g \ leftSide P m S g ⊆ tail P m S g :=
    fun _ h => (mem_sdiff.mp h).1
  have d : #(tail P m S g \ leftSide P m S g) ≤ #(rightSide P m S g) := by
    apply complement_bound (S:=S)
    intro x hx
    obtain ⟨sub,hit⟩ := mem_tail.mp (a hx)
    refine ⟨sub,mem_filter.mpr ⟨mem_powerset.mpr (sub_remove (Subset.refl _) _),?_⟩⟩
    rw [Finset.sdiff_sdiff_eq_self sub]
    exact hit.resolve_left fun n =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_powerset.mpr sub,n⟩)
  have i : #(tail P m S g ∩ leftSide P m S g) ≤ #(leftSide P m S g) :=
    card_le_card inter_subset_right
  have := card_sdiff_add_card_inter (tail P m S g) (leftSide P m S g)
  omega

theorem Frame.count (a : Frame P m S b g H) :
    #(tail P m S g) ≤ 2 * cost b #S #(tail P m S H) := by
  have c : #(rightTail P m S H) = #(tail P m S H) := by
    apply Nat.le_antisymm
    · apply complement_bound (S:=S)
      intro x hx
      obtain ⟨sub,e⟩ := mem_right_tail.mp hx
      exact ⟨sub,mem_tail.mpr ⟨sub_remove (Subset.refl _) _,e⟩⟩
    · apply complement_bound (S:=S)
      intro x hx
      obtain ⟨sub,e⟩ := mem_tail.mp hx
      refine ⟨sub,mem_right_tail.mpr ⟨sub_remove (Subset.refl _) _,?_⟩⟩
      rw [Finset.sdiff_sdiff_eq_self sub]
      exact e
  have u := a.right.estimate
  rw [c] at u
  rw [two_mul]
  exact (tail_union _ _ _ _).trans (Nat.add_le_add a.left.estimate u)

#print axioms Frame.left
#print axioms Frame.right
#print axioms tail_union
#print axioms Frame.count

end ThreeCubesResearch.SCrit
