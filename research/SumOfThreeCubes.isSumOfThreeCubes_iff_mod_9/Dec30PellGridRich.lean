import Dec30PellGridShift

/-! Extending a finite family of simultaneous cube tests by an arbitrarily large new prime. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

namespace Seed
variable {s : Seed n P} {S T : Finset ℕ} {p : ℕ}

def Rich (s : Seed n P) (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, s.Good p ∧ 3 ∣ p-1 ∧ s.Period p (p-1)) ∧
    ∀ t : ℕ → ℤ, (∀ p ∈ S, (t p:ZMod p)≠0) →
      ∃ a : ℕ, ∀ p ∈ S, s.Hit p (t p) a

theorem empty (s : Seed n P) : s.Rich ∅ := by simp [Rich]

theorem Rich.restrict (i : s.Rich S) (h : T ⊆ S) : s.Rich T := by
  refine ⟨fun q v => i.1 _ (h v),?_⟩
  intro t a
  let u := fun p : ℕ => if p ∈ T then t p else 1
  have v (q : ℕ) (b : q ∈ S) : (u q:ZMod q)≠0 := by
    let : Fact q.Prime := ⟨(i.1 q b).1.prime⟩
    by_cases k : q ∈ T
    · simpa [u,k] using a q k
    simp [u,k]
  obtain ⟨j,l⟩ := i.2 u v
  exact ⟨j,fun q b => by simpa [u,b] using l q (h b)⟩

theorem Rich.extend (i : s.Rich S) (D : ℕ) : ∃ p, D< p ∧ s.Rich (insert p S) := by
  let M := ∏ q ∈ S, (q-1)
  have mp : 0< M := Finset.prod_pos (fun q v => Nat.sub_pos_of_lt (i.1 q v).1.prime.one_lt)
  obtain ⟨p,l,g⟩ := s.long_exists (3000*M) D
  obtain ⟨d,f⟩ := Long.all_shifts mp g
  refine ⟨p,l,⟨?_,?_⟩⟩
  · intro q v
    rcases Finset.mem_insert.mp v with rfl|m
    · exact ⟨g.1,g.2.2.2.1,d⟩
    exact i.1 _ m
  intro t a
  obtain ⟨u,b⟩ := i.2 t (fun _ h => a _ (Finset.mem_insert_of_mem h))
  obtain ⟨j,r⟩ := f u (t p) (a p (Finset.mem_insert_self _ _))
  refine ⟨u+M*j,?_⟩
  intro q v
  rcases Finset.mem_insert.mp v with rfl|m
  · exact r
  exact (b q m).add (i.1 q m).2.2
    (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun x : ℕ => x-1) m) _)

#print axioms Rich.restrict
#print axioms Rich.extend
end Seed

end ThreeCubesResearch.PellGrid
