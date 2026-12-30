import Dec30VTUniversal

/-! On a prescribed finite list of exponents the logarithmic price loss disappears. -/
namespace ThreeCubesResearch.VT.Index

open WT NX.Toric Monitor Finset
open scoped Classical

set_option maxHeartbeats 1800000

variable {n A B : ℤ} {P : Test} {f : ℕ → ℕ} {k t j J : ℕ}

theorem late_initial (r : Universal f) {x : ℤ} (v : x≠0) (u : (x^3).natAbs≤f 0)
    (i : ℕ) : PellGrid.Cube (f (i+1)) (1*x^3) := by
  have y : x.natAbs≤(x^3).natAbs := by
    rw [Int.natAbs_pow]
    have z := Int.natAbs_pos.mpr v
    exact Nat.le_self_pow (by decide) _
  exact ⟨x,PellGrid.away v (lt_of_le_of_lt (y.trans u) (r.mono (by omega))),by simp⟩

variable (s : PellGrid.Seed n P)

theorem pass (r : Universal f) (h : Trivial (point s j).a (point s j).b)
    (l : max (point s j).a.natAbs (point s j).b.natAbs ≤ f 0) (t : ℕ) :
    Listens s f 0 t j := by
  let u := point s j
  have g := u.mixed
  obtain ⟨x,y,z,a,b,_⟩ := g.row.ratio g.dn g.pr h
  obtain ⟨v,w,_⟩ := g.row.nz g.dn
  change max u.a.natAbs u.b.natAbs ≤ f 0 at l
  rw [a,b] at l
  intro i _
  change ∃ u' : ℤ, PellGrid.Cube _ (u'*u.a) ∧ PellGrid.Cube _ (u'*u.b)
  rw [a,b]
  exact ⟨1,late_initial r (by intro l;exact v (by simp [a,l])) (le_of_max_le_left l) _,
    late_initial r (by intro l;exact w (by simp [b,l])) (le_of_max_le_right l) _⟩

theorem front (w : 2*J+1<3^(t+1)) (B : ℕ) :
    ∃ f, B≤f 0 ∧ Universal f ∧
      (∃ a M : ℕ, 0<M ∧ ∀ l : ℕ, Listens s f 0 t (a+M*l)) ∧
      (∀ j : ℕ, j<J → (Listens s f 0 t j ↔ Trivial (point s j).a (point s j).b)) := by
  let W := (range J).filter (fun j => ¬Trivial (point s j).a (point s j).b)
  let S := W.image (label s)
  let L := (range J).sup fun j => max (point s j).a.natAbs (point s j).b.natAbs
  let H := B + bound s + L
  have z : Labels S := by
    intro m y
    obtain ⟨i,x,rfl⟩ := mem_image.mp y
    have g := (point s i).mixed
    exact untrivial (mem_filter.mp x).2 (g.row.nz g.dn).2.1
  have a : S.card≤J := by
    refine card_image_le.trans ?_
    simpa only [card_range] using card_filter_le (range J) (fun j =>
      ¬Trivial (point s j).a (point s j).b)
  obtain ⟨f,u,r,k⟩ := AP.prefix_test z H t (by omega)
  have g : B≤f 0 := by unfold H at u;omega
  have d : bound s≤f 0 := by unfold H at u;omega
  have c : L≤f 0 := by unfold H at u;omega
  refine ⟨f,g,r,offer s r d t,?_⟩
  intro j h
  constructor
  · intro y
    by_contra v
    have m : label s j∈S :=
      mem_image_of_mem (label s) (mem_filter.mpr ⟨mem_range.mpr h,v⟩)
    obtain ⟨i,e,n⟩ := k _ m
    have g := (Matches.good r y i e).2
    rw [zero_add] at g
    exact n g
  exact fun l => pass s r l ((le_sup (f:=fun j =>
    max (point s j).a.natAbs (point s j).b.natAbs) (mem_range.mpr h)).trans c) t

def Fast (s : PellGrid.Seed n P) :=
  ∃ t J B : ℕ, 2*J+1<3^(t+1) ∧ bound s≤B ∧
    ∀ f : ℕ → ℕ, B≤f 0 → Universal f → ∃ j : ℕ, j<J ∧ Listens s f 0 t j

theorem fast_iff : Fast s ↔ Found s := by
  constructor
  · rintro ⟨t,J,B,w,_,g⟩
    obtain ⟨f,y,r,_,h⟩ := front s w B
    obtain ⟨j,k,l⟩ := g f y r
    exact ⟨j,(h j k).mp l⟩
  rintro ⟨j,h⟩
  obtain ⟨t,g⟩ := pow_unbounded_of_one_lt (2*(j+1)+1) (by decide : 1<(3:ℕ))
  refine ⟨t,j+1,max (bound s) (max (point s j).a.natAbs (point s j).b.natAbs),
    by rw [pow_succ];omega,le_max_left _ _,?_⟩
  exact fun f i r => ⟨j,by omega,pass s r h (le_of_max_le_right i) t⟩

#print axioms front
#print axioms fast_iff

end ThreeCubesResearch.VT.Index
