import Dec29ICNSectionThin

/-! A finite set of residue classes controls the number of points in
every translated integral box. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section
open Finset
open scoped Classical

private def rotate {K : Type*} (v : Triple K) : Triple K := (v.2.1,v.2.2,v.1)

theorem hit_sift (ε : ℝ) (he : 0<ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ s : Finset (Triple (ZMod m)),
      (∀ x y z : ℤ, Hit x y z → cast3 m x y z ∈ s) ∧ (s.card:ℝ)≤(m:ℝ)^3*ε := by
  obtain ⟨m,m0,t,h,b⟩ := tiny_sift (ε/3) (by positivity)
  refine ⟨m,m0,t ∪ (t.image rotate ∪ t.image (rotate ∘ rotate)),?_,?_⟩
  · intro x y z e
    rcases hit_norm e with a|a|a
    · exact mem_union_left _ (h x y z a)
    · rw [show sum x y z=sum y z x by unfold sum;ring] at a
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,h y z x a,rfl⟩))
    rw [show sum x y z=sum z x y by unfold sum;ring] at a
    exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨_,h z x y a,rfl⟩))
  refine le_trans (b:=((t.card+(t.card+t.card):ℕ):ℝ)) ?_ ?_
  · norm_cast
    exact (card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le)) _)
  push_cast
  linarith

def box (L : ℕ) (a b c : ℤ) : Finset (Triple ℤ) :=
  Ico a (a+L) ×ˢ (Ico b (b+L) ×ˢ Ico c (c+L))

def sectionPoints (L : ℕ) (a b c : ℤ) :=
  (box L a b c).filter fun v => Hit v.1 v.2.1 v.2.2

private def tag (m : ℕ) (a x : ℤ) := (x-a).toNat / m

private def encode (m : ℕ) (a b c : ℤ) (v : Triple ℤ) :
    Triple (ZMod m) × Triple ℕ :=
  (cast3 m v.1 v.2.1 v.2.2,tag m a v.1,tag m b v.2.1,tag m c v.2.2)

variable {L m : ℕ} {a b c : ℤ}

private theorem tag_lt {x : ℤ} (h : x ∈ Ico a (a+L)) : tag m a x < L/m+1 := by
  have u := mem_Ico.mp h
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

private theorem tag_inj (m0 : 0 < m) {x y : ℤ} (hx : x ∈ Ico a (a+L))
    (hy : y ∈ Ico a (a+L)) (d : (x:ZMod m)=y) (e : tag m a x=tag m a y) :
    x=y := by
  let : NeZero m := ⟨m0.ne'⟩
  have l : 0≤x-a := sub_nonneg.mpr (mem_Ico.mp hx).1
  have r : 0≤y-a := sub_nonneg.mpr (mem_Ico.mp hy).1
  have v : (x-a).toNat=(y-a).toNat := by
    apply (Nat.residueClassesEquiv m).injective
    refine Prod.ext ?_ e
    change ((x-a).toNat:ZMod m)=((y-a).toNat:ZMod m)
    have cv (u : ℤ) (he : 0≤u) : (u.toNat:ZMod m)=u := by
      rw [←Int.cast_natCast,Int.toNat_of_nonneg he]
    rw [cv _ l,cv _ r,Int.cast_sub,Int.cast_sub,d]
  omega

private theorem encode_inj (m0 : 0 < m) :
    Set.InjOn (encode m a b c) (sectionPoints L a b c) := by
  rintro ⟨x,y,z⟩ hx ⟨u,v,w⟩ hu d
  simp only [mem_coe,sectionPoints,mem_filter,box,mem_product] at hx hu
  simp only [encode,cast3,Prod.mk.injEq] at d
  exact Prod.ext (tag_inj m0 hx.1.1 hu.1.1 d.1.1 d.2.1)
    (Prod.ext (tag_inj m0 hx.1.2.1 hu.1.2.1 d.1.2.1 d.2.2.1)
      (tag_inj m0 hx.1.2.2 hu.1.2.2 d.1.2.2 d.2.2.2))

theorem box_bound (m0 : 0 < m) {s : Finset (Triple (ZMod m))}
    (h : ∀ x y z : ℤ, Hit x y z → cast3 m x y z ∈ s) :
    (sectionPoints L a b c).card ≤ s.card*(L/m+1)^3 := by
  let r := range (L/m+1)
  let T := s ×ˢ (r ×ˢ (r ×ˢ r))
  have card : T.card=s.card*(L/m+1)^3 := by simp only [T,r,Finset.card_product,Finset.card_range];ring
  rw [←card]
  apply card_le_card_of_injOn _ _ (encode_inj m0)
  rintro ⟨x,y,z⟩ hx
  simp only [mem_coe,sectionPoints,mem_filter,box,mem_product] at hx
  simp only [mem_coe,encode,T,r,mem_product,mem_range]
  exact ⟨h x y z hx.2,tag_lt hx.1.1,tag_lt hx.1.2.1,tag_lt hx.1.2.2⟩

#print axioms hit_sift
#print axioms box_bound
end ThreeCubesResearch.ICN.Section
