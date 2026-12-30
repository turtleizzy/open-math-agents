import Dec30VTFull

/-! On each Pell walk there are full progressions of individual tests. -/
namespace ThreeCubesResearch.VT.Solo

open Finset Monitor WT NX.Toric PellGrid Index

set_option maxHeartbeats 2100000

variable {n : ℤ} {P : Test} {k t : ℕ} {f : ℕ → ℕ}

theorem progress (s : Seed n P) (r : Universal f) (h : bound s≤f k) (t : ℕ) :
    ∃ a M : ℕ, 0<M ∧ ∀ j : ℕ, let g := point s (a+M*j)
      Pass f k t g.a g.b g.c := by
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
  intro j g
  have y (i : ℕ) (it : i<t) : WT.Good (f (k+i+1)) g.a ∧
      WT.Good (f (k+i+1)) g.b ∧ WT.Good (f (k+i+1)) g.c := by
    have c : f (k+i+1)∈S := mem_image_of_mem (fun i => f (k+i+1)) (mem_range.mpr it)
    have d : f (k+i+1)-1∣M*j :=
      dvd_mul_of_dvd_left (dvd_prod_of_mem (fun p => p-1) c) _
    have w := (z _ c).add (b.1 _ c).2.2 d _ _ _ g.d g.mixed.row.level
      (by rw [g.x]) (by rw [g.y])
    have p := (r.step (k+i)).1
    exact ⟨Slope.good w.1 p,Slope.good w.2.1 p,Slope.good w.2.2 p⟩
  exact ⟨fun i l => (y i l).1,fun i l => (y i l).2.1,fun i l => (y i l).2.2⟩

theorem walk (s : Seed n P) (z : Log.Track f) (h : bound s≤f k) (t : ℕ) :
    ∃ a M : ℕ, 0<M ∧ ∀ j : ℕ, let g := point s (a+M*j)
      Pass f k t g.a g.b g.c ∧
      (Menu.Cubes g.a g.b g.c ∨
        (Payment k t 2 (factor n s.u s.v*g.d.natAbs) ∧
          Payment k t 4 ((n.natAbs+1)*g.d.natAbs^3))) := by
  obtain ⟨a,M,b,w⟩ := progress s (Log.universal z) h t
  refine ⟨a,M,b,?_⟩
  intro j g
  have y : g.d*s.v=s.u*g.c := (mul_comm _ _).trans (frame s (a+M*j))
  have u := slope z g.mixed (w j) s.neg.ne s.pos.ne' y
  have v := any_row z g.mixed.row g.mixed.pr g.mixed.dn (w j)
  exact ⟨w j,or_iff_not_imp_left.mpr fun l => ⟨u.resolve_left l,v.resolve_left l⟩⟩

#print axioms progress
#print axioms walk

end ThreeCubesResearch.VT.Solo
