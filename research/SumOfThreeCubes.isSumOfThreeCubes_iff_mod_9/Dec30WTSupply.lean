import Dec30WTWindow

/-! All admissible levels have grids passing every prescribed finite block, even with the trivial class excluded. -/
namespace ThreeCubesResearch.WT

open Finset CubeDetect Monitor AP
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {M C ε : ℝ} {U T : Finset ℤ} {E W : ℤ → ℝ} {p k j : ℕ} {m : ℤ}

variable {i r s t a b : ℕ} {V : Finset (ℕ × ℕ)}

open NX.Toric

variable {f : ℕ → ℕ} {A B C' D G n : ℤ}

def Spread (f : ℕ → ℕ) (n : ℤ) : Prop :=
  ∃ k : ℕ, ∀ t : ℕ, Grid n (fun A _ C _ =>
    Matches f k t A C ∧ ¬Trivial A C ∧ 3^t≤9*2^k*height (volume (A*C^2)))

theorem supply (r : Rapid f) (g : Interpolate f n) : Spread f n := by
  obtain ⟨w,k,_,_,_,h⟩ := g
  refine ⟨k,fun t => ?_⟩
  let S := (range t).image (fun i => f (k+i+1))
  have e : (↑S : Set ℕ) ⊆ tail f k := by
    intro p i
    obtain ⟨a,_,rfl⟩ := mem_image.mp i
    exact ⟨k+a,by omega,rfl⟩
  have l (p) (i : p ∈ S) : ((1:ℤ):ZMod p)≠0 := by
    let : Fact p.Prime := ⟨(r.1.primes (e i)).1⟩
    simp
  have d := h S e (fun _ => 1) l {1}
  intro bad
  obtain ⟨s,u,j,q⟩ := d bad
  refine ⟨s,u,j,?_⟩
  intro blocked
  obtain ⟨y,i,l,A,B,C,D,a,⟨_,b,_,z⟩,v⟩ := q blocked
  have m : Matches f k t A C := by
    intro p y
    have q := b _ (mem_image_of_mem (fun i => f (k+i+1)) (mem_range.mpr y))
    exact ⟨1,q.1,q.2.2⟩
  have t : ¬Trivial A C := by
    rintro ⟨v,p⟩
    exact z 1 (mem_singleton_self _) ⟨v,by simpa using p⟩
  have w := dichotomy r (a.row.nz a.dn).2.2 m
  exact ⟨y,i,l,A,B,C,D,a,⟨m,t,w.resolve_left t⟩,v⟩

open SumOfThreeCubes
theorem combined :
    ∃ f, Rapid f ∧
      (∀ n : ℤ, n≠0 → ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) → Spread f n) ∧
      (∀ n : ℤ, Window f n ↔ IsSumOfThreeCubes n) ∧
      ((∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) ↔
        ∀ n : ℤ, n≠0 → Interpolate f n → Window f n) := by
  obtain ⟨f,_,r⟩ := exists_rapid 1
  exact ⟨f,r,fun _ z h => supply r ((interpolate_iff r.1 z).mpr h),window_iff r,criterion r⟩

#print axioms supply
#print axioms combined
end

end ThreeCubesResearch.WT
