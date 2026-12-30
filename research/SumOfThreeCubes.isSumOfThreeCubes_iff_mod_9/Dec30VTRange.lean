import Dec30VTUniform

/-! For one universal sequence, every Pell walk has passing progressions. Any such row
with a sufficiently small minimum gcd is already an integer solution. -/
namespace ThreeCubesResearch.VT.Menu

open NX.Toric Monitor PellGrid Finset Index

set_option maxHeartbeats 1900000

variable {n : ℤ} {P : Test} {k t : ℕ} {f : ℕ → ℕ}

theorem progress (s : Seed n P) (r : Universal f) (h : bound s≤f k) (t : ℕ) :
    ∃ a M : ℕ, 0<M ∧ ∀ j : ℕ, let g := point s (a+M*j)
      Pass (shift f k) t g.a g.b g.c := by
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
  intro j g i it
  have y : f (k+i+1)∈S := mem_image_of_mem (fun i => f (k+i+1)) (mem_range.mpr it)
  have d : f (k+i+1)-1∣M*j :=
    dvd_mul_of_dvd_left (dvd_prod_of_mem (fun p => p-1) y) _
  exact ⟨1,(z _ y).add (b.1 _ y).2.2 d _ _ _ g.d g.mixed.row.level
    (by rw [g.x]) (by rw [g.y])⟩

theorem walk (B : ℕ) :
    ∃ f : ℕ → ℕ, f 0=B ∧ Universal f ∧ (∀ n : ℤ, Aim f n ↔ Good n) ∧
      ∀ (n : ℤ) (P : Test) (s : Seed n P) (k : ℕ), bound s≤f k →
      ∀ (t G : ℕ), charge n G k<2*3^t →
        ∃ a M : ℕ, 0<M ∧ ∀ j : ℕ, let g := point s (a+M*j)
          Pass (shift f k) t g.a g.b g.c ∧
            (Cubes g.a g.b g.c ∨
              (G<Int.gcd g.d g.a ∧ G<Int.gcd g.d g.b ∧ G<Int.gcd g.d g.c ∧ G^3<g.d.natAbs^2)) := by
  obtain ⟨f,y,r,v,w⟩ := uniform B
  refine ⟨f,y,r,w,?_⟩
  intro n P s k e t G l
  obtain ⟨a,M,u,h⟩ := progress s r e t
  refine ⟨a,M,u,?_⟩
  intro j
  let g := point s (a+M*j)
  refine ⟨h j,?_⟩
  have q := v _ _ _ _ l _ _ _ _ g.mixed.row g.mixed.pr g.mixed.dn
  by_cases i : Cheap G g.a g.b g.c g.d ∨ g.d.natAbs^2≤G^3
  · exact .inl (q i (h j))
  right
  unfold Cheap at i
  change G<Int.gcd g.d g.a ∧ G<Int.gcd g.d g.b ∧ G<Int.gcd g.d g.c ∧ G^3<g.d.natAbs^2
  omega

#print axioms progress
#print axioms walk

end ThreeCubesResearch.VT.Menu
