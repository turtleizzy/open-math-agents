import Dec27CRSparse

/-! Proportionality of the two end directions for every normalized sextic
whose ends differ by exchanging the first two coordinates. -/

namespace ThreeCubesResearch.CubicReturn
open Polynomial
variable {K : Type*} [Field K] {s : Finset ℕ} {f : ℕ → ℤ}
  {e p q : ℤ} {v : ℕ → V K} {N : K}

noncomputable def chart (s : Finset ℕ) (v : ℕ → V K) : V (Polynomial K) :=
  fun k => ∑ i ∈ s, C (v i k)*X^i

def bottom (s : Finset ℕ) (f : ℕ → ℤ) (p q : ℤ) (j : ℕ) : Finset ℕ :=
  s.filter fun i => height 3 f p q i = height 3 f p q j

structure Graded (s : Finset ℕ) (f : ℕ → ℤ) (e : ℤ) (v : ℕ → V K) (N : K) : Prop
    extends Shape s f e where
  nonempty : N ≠ 0
  prim : ∀ k ∈ s, v k ≠ 0
  faces : ∀ p q : ℤ, 0 < q → ∀ j ∈ s, Lowest 3 s f p q j →
    height 3 f p q j ≤ 0 ∧
    form (chart (bottom s f p q j) v) =
      if height 3 f p q j=0 then C N * X^9 else 0

theorem chart_coeff {i : ℕ} (h : i ∈ s) (v : ℕ → V K) (k : Fin 3) :
    (chart s v k).coeff i = v i k := by
  simp [chart,h]

theorem Graded.find (o : Graded s f e v N) (ch : (3:K) ≠ 0)
    (P : ℕ → Prop) (p0 : P 0) (p6 : ¬ P 6)
    (stable : ∀ i j, P i → Ray (v i) (v j) → P j) :
    ∃ i j p q, Edge s f i j p q ∧ P i ∧ ¬ P j := by
  obtain ⟨i,si,j,sj,a,b,ij,pi,pj,hb,lo,eq⟩ :=
    change 3 f P 6 o.left o.right o.bound p0 p6
  obtain ⟨le,face⟩ := o.faces a b hb j sj lo
  have hz : height 3 f a b j=0 := by
    by_contra h
    rw [if_neg h] at face
    apply pj
    exact stable i j pi (rayOfForm (i:=i) (j:=j) ch face (o.prim i si) (o.prim j sj)
      (chart_coeff (s:=bottom s f a b j) (Finset.mem_filter.mpr ⟨si,eq⟩) _)
      (chart_coeff (s:=bottom s f a b j) (Finset.mem_filter.mpr ⟨sj,rfl⟩) _))
  exact ⟨i,j,a,b,⟨si,sj,ij,hb,eq.trans hz,hz,lo⟩,pi,pj⟩

theorem Edge.polar {i j : ℕ} (h : Edge s f i j p q)
    (o : Graded s f e v N) (ch : (3:K) ≠ 0) : Separate (v i) (v j) := by
  have be : bottom s f p q j={i,j} := by
    ext k
    simp only [bottom,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,h.hj]
    constructor
    · rintro ⟨sk,hk⟩
      exact h.only o.toShape k sk hk
    rintro (rfl|rfl)
    · exact ⟨h.mem,h.hi⟩
    exact ⟨h.mem',h.hj⟩
  have hf := (o.faces p q h.pos j h.mem' h.low).2
  rw [if_pos h.hj,be] at hf
  have ij : i ∉ ({j} : Finset ℕ) := by simpa using h.before.ne
  have ea : chart {i,j} v = fun k => C (v i k) * X^i + C (v j k) * X^j := by
    funext k
    unfold chart
    rw [Finset.sum_insert ij,Finset.sum_singleton]
  rw [ea] at hf
  exact asymmetric ch o.nonempty (h.pattern o.toShape) hf

theorem Graded.transport (o : Graded s f e v N) (ch : (3:K) ≠ 0) :
    Ray (v 0) (v 6) ∨ Separate (v 0) (v 6) := by
  by_cases h : Ray (v 0) (v 6)
  · exact Or.inl h
  obtain ⟨i,j,a,b,edge,ri,_⟩ := o.find ch (fun k => Ray (v 0) (v k)) (Ray.refl _) h
    (fun _ _ r s => r.trans s)
  obtain ⟨x,y,u,w,edge',_,ry⟩ := o.find ch (fun k => ¬Ray (v k) (v 6)) h
    (fun m => m (Ray.refl _)) (fun _ _ r s t => r (s.trans t))
  obtain ⟨rfl,rfl⟩ := edge.unique o.toShape edge'
  have rj := not_not.mp ry
  right
  intro e
  apply edge.polar o ch
  exact ((ri.polar_iff rj.symm).symm.trans e).trans (rj.symm.polar_iff ri)

theorem Graded.mirrored (o : Graded s f e v N) (ch : (3:K) ≠ 0)
    (r : Ray (v 6) (reflect (v 0))) : Ray (v 0) (v 6) := by
  rcases o.transport ch with same|sep
  · exact same
  exfalso
  apply mirror (v 0)
  intro b
  apply sep
  have a := Ray.refl (v 0)
  exact ((a.polar_iff r).trans b).trans ((r.polar_iff a).symm)

#print axioms Graded.transport
#print axioms Graded.mirrored
end ThreeCubesResearch.CubicReturn
