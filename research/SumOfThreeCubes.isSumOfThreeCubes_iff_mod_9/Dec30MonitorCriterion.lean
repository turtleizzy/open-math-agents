import Dec30MonitorReflect

/-! The exact integer representation criterion along the same detecting sequence. -/
namespace ThreeCubesResearch.Monitor

open Finset PellGrid CubeDetect NX.Toric
open scoped Classical

set_option maxHeartbeats 1800000

variable {p B j : ℕ} {n m : ℤ} {P : Test}

open PellGrid.Seed

variable {f : ℕ → ℕ} {s : Seed n P} {S : Finset ℕ}

theorem late (r : Universal f) {i : ℤ} (v : i≠0)
    {k : ℕ} (u : i.natAbs≤ k) (h : p ∈ tail f k) : PellGrid.Cube p (1*i^3) := by
  obtain ⟨j,w,rfl⟩ := h
  let : Fact (Nat.Prime (f (j+1))) := ⟨(r.step j).1⟩
  have y : j+1 ≤ f (j+1) := r.mono.id_le _
  exact ⟨i,PellGrid.away v (by omega),by simp⟩

def Fixed (f : ℕ → ℕ) (m : ℤ) :=
  ∃ a b c d : ℤ, Row m a b c d ∧ Primitive a b c ∧ d≠0 ∧ ∃ k : ℕ, Same f k a b

theorem fixed_iff (r : Universal f) (m : ℤ) : Fixed f m ↔ NX.Toric.Good m := by
  constructor
  · rintro ⟨a,b,c,d,u,x,z,k,h⟩
    exact ⟨a,b,c,d,u,x,z,r.trivial h (u.nz z).2.1⟩
  rintro ⟨a,b,c,d,u,x,z,q⟩
  obtain ⟨i,j,l,rfl,rfl,rfl⟩ := u.ratio z x q
  obtain ⟨e,t,_⟩ := u.nz z
  refine ⟨_,_,_,_,u,x,z,i.natAbs+j.natAbs,?_⟩
  intro p h
  exact ⟨1, late r (by rintro rfl; simp at e) (by omega) h,
    late r (by rintro rfl; simp at t) (by omega) h⟩

def Complete (f : ℕ → ℕ) (n : ℤ) : Prop :=
  (∃ x y : ℤ, x^3+y^3=n) ∨ ∃ g m : ℤ, 0< g ∧ n=g^3*m ∧ Fixed f m

theorem criterion (r : Universal f) (n : ℤ) :
    Complete f n ↔ ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  simp only [Complete,fixed_iff r,NX.Toric.criterion]

#print Complete
#print axioms criterion

end ThreeCubesResearch.Monitor
