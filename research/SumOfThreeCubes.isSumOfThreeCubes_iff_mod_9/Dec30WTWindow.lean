import Dec30WTOverlap
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! The finite block criterion measures only primes which can occur in two entries. -/
namespace ThreeCubesResearch.WT

open Finset CubeDetect Monitor AP
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {M C ε : ℝ} {U T : Finset ℤ} {E W : ℤ → ℝ} {p k j : ℕ} {m : ℤ}

variable {i r s t a b : ℕ} {V : Finset (ℕ × ℕ)}

open NX.Toric

variable {f : ℕ → ℕ} {A B C' D G n : ℤ}

def Small (f : ℕ → ℕ) (n : ℤ) :=
  ∃ A B C D : ℤ, Row n A B C D ∧ Primitive A B C ∧ D≠0 ∧
    ∃ k t, Matches f k t A B ∧ 9*2^k*height (overlap A B C)<3^t

theorem exceeds (r : Rapid f) (a : Row n A B C' D) (h : D≠0) (l : Matches f k t A B)
    (v : ¬Trivial A B) : 3^t≤9*2^k*height (overlap A B C') := by
  obtain ⟨x,y,z⟩ := a.nz h
  have u : 0< overlap A B C' := Nat.gcd_pos_of_pos_left _
    (Int.natAbs_pos.mpr (mul_ne_zero x y))
  have m := Nat.le_of_dvd u (shared a h).2
  exact ((dichotomy r y l).resolve_left v).trans (Nat.mul_le_mul_left _ (mono_height m))

theorem small_iff (r : Rapid f) (n : ℤ) : Small f n ↔ NX.Toric.Good n := by
  constructor
  · rintro ⟨a,b,c,d,e,l,y,k,t,i,u⟩
    exact ⟨a,b,c,d,e,l,y,Classical.byContradiction fun v => u.not_ge (exceeds r e y i v)⟩
  intro h
  obtain ⟨a,b,c,d,e,l,y,k,w⟩ := (fixed_iff r.1 n).mpr h
  obtain ⟨t,z⟩ := pow_unbounded_of_one_lt (9*2^k*height (overlap a b c))
    (by decide : 1<(3:ℕ))
  exact ⟨a,b,c,d,e,l,y,k,t,fun i _ => w _ ⟨k+i,by omega,rfl⟩,z⟩

open SumOfThreeCubes

def Window (f : ℕ → ℕ) (n : ℤ) : Prop :=
  (∃ x y : ℤ, x^3+y^3=n) ∨ ∃ g m : ℤ, 0< g ∧ n=g^3*m ∧ Small f m

theorem window_iff (r : Rapid f) (n : ℤ) : Window f n ↔ IsSumOfThreeCubes n := by
  simp only [Window,small_iff r,←NX.Toric.criterion]
  exact ⟨fun ⟨x,y,z,w⟩ => ⟨x,y,z,w.symm⟩,fun ⟨x,y,z,w⟩ => ⟨x,y,z,w.symm⟩⟩

theorem criterion (r : Rapid f) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) ↔
    ∀ n : ℤ, n≠0 → Interpolate f n → Window f n := by
  constructor
  · exact fun h n z v => (window_iff r n).mpr ((h n).mpr ((interpolate_iff r.1 z).mp v))
  intro h n
  refine ⟨mod_9_of_isSumOfThreeCubes n,fun u => ?_⟩
  by_cases z : n=0
  · exact ⟨0,0,0,by simp [z]⟩
  exact (window_iff r n).mp (h n z ((interpolate_iff r.1 z).mpr u))

#print Window
#print axioms window_iff
#print axioms criterion
end

end ThreeCubesResearch.WT
