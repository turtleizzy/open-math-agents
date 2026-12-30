import Dec30VTIndex

/-! For any fixed Pell seed choose a row at every exponent and recover simultaneous unit tests. -/
namespace ThreeCubesResearch.VT.Index

open WT NX.Toric Monitor Finset
open scoped Classical

set_option maxHeartbeats 1800000

variable {n : ℤ} {P : Test} {f : ℕ → ℕ} {k t j : ℕ}

structure Entry (s : PellGrid.Seed n P) (j : ℕ) where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  mixed : Mixed n a b c d
  holds : P a b c d
  x : X n s.u s.v c = (s.walk j).1
  y : Y s.v a b = (s.walk j).2

variable (s : PellGrid.Seed n P)

noncomputable def point (j : ℕ) : Entry s j := Classical.choice (by
  obtain ⟨a,b,c,d,r,h,x,y⟩ := s.decode j
  exact ⟨⟨a,b,c,d,r,h,x,y⟩⟩)

noncomputable def label (j : ℕ) := (point s j).a*(point s j).b^2

def Listens (f : ℕ → ℕ) (k t j : ℕ) :=
  Matches f k t (point s j).a (point s j).b

theorem rich_start (a : Universal f) (v : bound s≤f k) {S : Finset ℕ}
    (i : (↑S : Set ℕ) ⊆ tail f k) : s.Rich S := by
  induction S using Finset.induction_on_max with
  | empty => exact PellGrid.Seed.empty _
  | insert p S w ih =>
    obtain ⟨j,h,rfl⟩ := i (mem_insert_self p S)
    have g : (↑S : Set ℕ) ⊆ tail f k := fun _ h => i (mem_insert_of_mem h)
    have x := ih g
    have d := (a.step j).long (s:=s) (v.trans (a.mono.monotone h))
    obtain ⟨b,u⟩ := PellGrid.Seed.Long.all_shifts (Nat.factorial_pos _) d
    constructor
    · intro q e
      rcases mem_insert.mp e with rfl|m
      · exact ⟨d.1,d.2.2.2.1,b⟩
      exact x.1 _ m
    intro t y
    obtain ⟨l,a'⟩ := x.2 t (fun _ e => y _ (mem_insert_of_mem e))
    obtain ⟨r,z⟩ := u l _ (y _ (mem_insert_self _ _))
    refine ⟨l+(f j).factorial*r,?_⟩
    intro q e
    rcases mem_insert.mp e with rfl|m
    · exact z
    exact (a' q m).add (x.1 q m).2.2 (dvd_mul_of_dvd_left (earlier a (g m) (w q m)) _)

theorem offer (r : Universal f) (h : bound s≤f k) (t : ℕ) :
    ∃ a M : ℕ, 0<M ∧ ∀ j : ℕ, Listens s f k t (a+M*j) := by
  let S := (range t).image (fun i => f (k+i+1))
  have e : (↑S : Set ℕ) ⊆ tail f k := by
    intro p i
    obtain ⟨a,_,rfl⟩ := mem_image.mp i
    exact ⟨k+a,by omega,rfl⟩
  have l (p) (i : p ∈ S) : ((1:ℤ):ZMod p)≠0 := by
    let : Fact p.Prime := ⟨(r.primes (e i)).1⟩
    simp
  have b := rich_start s r h e
  obtain ⟨a,z⟩ := b.2 (fun _ => 1) l
  let M := ∏ p ∈ S, (p-1)
  have u : 0<M := prod_pos fun p w => Nat.sub_pos_of_lt (b.1 p w).1.prime.one_lt
  refine ⟨a,M,u,?_⟩
  intro j i it
  let g := point s (a+M*j)
  have y : f (k+i+1)∈S := mem_image_of_mem (fun i => f (k+i+1)) (mem_range.mpr it)
  have d : f (k+i+1)-1∣M*j :=
    dvd_mul_of_dvd_left (dvd_prod_of_mem (fun p => p-1) y) _
  have w := (z _ y).add (b.1 _ y).2.2 d _ _ _ g.d g.mixed.row.level
    (by rw [g.x]) (by rw [g.y])
  exact ⟨1,w.1,w.2.1⟩

theorem detect {T : Table} {i : ℕ} (r : Detects T f) (row : T i=label s)
    (h : Listens s f k t j)
    (small : 9*2^k*height ((i+2)*(j+1)) < 2*3^t) :
    Trivial (point s j).a (point s j).b := by
  by_contra v
  have q := r.2 i j k t
  rw [row] at q
  exact (not_lt_of_ge (q (untrivial v ((point s j).mixed.row.nz
    (point s j).mixed.dn).2.1) (fun l u => (Matches.good r.1 h l u).2))) small

#print axioms offer
#print axioms detect

end ThreeCubesResearch.VT.Index
