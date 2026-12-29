import Dec29SevenRankTwo

/-! A finite lattice box bound using only the nonzero differences, cross products and determinants. -/
namespace ThreeCubesResearch.Seven

open Stride FX.Mesh Finset

variable {S : Finset Vec} {P : Vec → Prop} {R L M D : ℤ}

theorem smallest (S : Finset Vec) (f : Vec → Vec) :
    (∀ x∈S, ∀ y∈S, f (x-y)=0) ∨
    (∃ x∈S, ∃ y∈S, f (x-y)≠0 ∧
      ∀ a∈S, ∀ b∈S, f (a-b)≠0 → sz (f (x-y)) ≤ sz (f (a-b))) := by
  classical
  by_cases e : ∀ x∈S, ∀ y∈S, f (x-y)=0
  · exact Or.inl e
  push Not at e
  obtain ⟨x,hx,y,hy,z⟩ := e
  let U := (S ×ˢ S).filter fun a => f (a.1-a.2) ≠ 0
  have n : U.Nonempty := ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,z⟩⟩
  obtain ⟨⟨u,v⟩,hu,m⟩ := exists_min_image U (fun a => sz (f (a.1-a.2))) n
  obtain ⟨t,g⟩ := mem_filter.mp hu
  exact Or.inr ⟨u,(mem_product.mp t).1,v,(mem_product.mp t).2,g,fun a ha b hb d =>
    m (a,b) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,d⟩)⟩

theorem rank_bound (b : ∀ x∈S, sz x≤ R) (h : ∀ x∈S, ∀ y∈S, P (x-y))
    (one : ∀ u, P u → u≠0 → L≤ sz u)
    (two : ∀ u v, P u → P v → cross u v≠0 → M≤ sz (cross u v))
    (d : 0< D) (three : ∀ u v w, P u → P v → P w → det u v w≠0 → D≤ |det u v w|) :
    S.card≤1 ∨ (S.card:ℤ)*L≤4*R ∨ (S.card:ℤ)*M≤32*R^2 ∨
      (S.card:ℤ)*D≤384*R^3 := by
  rcases smallest S id with a|⟨x,hx,y,hy,e,m⟩
  · exact Or.inl (card_le_one.mpr fun i hi j hj => sub_eq_zero.mp (a i hi j hj))
  let u := x-y
  have p : u≠0 := e
  have pu : P u := h _ hx _ hy
  have r : 0≤ R := (sz_nonneg _).trans (b x hx)
  have s (i) (hi : i∈S) (j) (hj : j∈S) : sz (i-j)≤2*R :=
    (sub_sz _ _).trans (by linarith [b i hi,b j hj])
  have upper : sz u≤2*R := s _ hx _ hy
  have low (i) (hi : i∈S) (j) (hj : j∈S) (ne : i≠j) : sz u ≤ sz (i-j) :=
    m i hi j hj (sub_ne_zero.mpr ne)
  right
  rcases smallest S (cross u) with l|⟨z,hz,t,ht,q,a⟩
  · exact Or.inl ((mul_le_mul_of_nonneg_left (one u pu p) (by positivity)).trans
      (rank_one b p upper low l))
  right
  let v := z-t
  let c := cross u v
  have cv : P v := h _ hz _ ht
  have pc : c≠0 := q
  have minc := two u v pu cv pc
  have a1 := sz_pos p
  have w : sz c ≤ 4*sz u*R := (cross_sz u v).trans
    (by linarith [mul_le_mul_of_nonneg_left (s z hz t ht) a1.le])
  have k : dot c u=0 := by simp [c,dot,cross]; ring
  have l (U : Finset Vec) (sub : U⊆S) (l : ∀ i∈U, ∀ j∈U, dot c i=dot c j) :
      (U.card:ℤ)*sz c ≤ 32*R^2 := by
    apply rank_two (fun i hi => b i (sub hi)) p upper
      (fun i hi j hj => low i (sub hi) j (sub hj)) pc w
      (fun i hi j hj => a i (sub hi) j (sub hj)) k
    intro i hi j hj
    rw [show dot c (i-j)=dot c i-dot c j by simp [dot];ring, l i hi j hj, sub_self]
  by_cases col : ∀ i∈S, ∀ j∈S, dot c i=dot c j
  · exact Or.inl ((mul_le_mul_of_nonneg_left minc (by positivity)).trans (l S (by simp) col))
  right
  have bd (i) (hi : i∈S) : |dot c i|≤3*sz c*R :=
    (dot_le _ _).trans (mul_le_mul_of_nonneg_left (b i hi) (by have := sz_nonneg c; positivity))
  have cut (i) (hi : i∈S) (j) (hj : j∈S) (ne : dot c i≠dot c j) : D ≤ |dot c i-dot c j| := by
    have eq : dot c i-dot c j=det u v (i-j) := by simp [det,c,dot]; ring
    rw [eq]
    exact three _ _ _ pu cv (h i hi j hj) (eq ▸ sub_ne_zero.mpr ne)
  push Not at col
  obtain ⟨i,hi,j,hj,ne⟩ := col
  have dd : D≤2*(3*sz c*R) := (cut i hi j hj ne).trans
    ((abs_sub _ _).trans (by linarith [bd i hi,bd j hj]))
  have f := slices S (dot c) d dd (by positivity : 0≤32*R^2) bd cut l
  apply le_of_mul_le_mul_right _ (sz_pos pc)
  linarith

#print axioms rank_bound

end ThreeCubesResearch.Seven
