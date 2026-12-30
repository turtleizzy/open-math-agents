import Dec30MonitorLong

/-! Independent prescriptions on every finite subset of a tail, at any seed. -/
namespace ThreeCubesResearch.Monitor

open Finset PellGrid CubeDetect NX.Toric
open scoped Classical

set_option maxHeartbeats 1800000

variable {p B j : ℕ} {n m : ℤ} {P : Test}

open PellGrid.Seed

variable {f : ℕ → ℕ} {s : Seed n P} {S : Finset ℕ}

theorem earlier (a : Universal f) {q k : ℕ} (h : q ∈ tail f k) (i : q< f (j+1)) :
    q-1 ∣ (f j).factorial := by
  have v := (a.primes h).1.one_lt
  obtain ⟨l,_,rfl⟩ := h
  have g := a.mono.monotone (show l+1≤ j by have := a.mono.lt_iff_lt.mp i; omega)
  exact Nat.dvd_factorial (by omega) (by omega)

theorem rich (a : Universal f) (i : (↑S : Set ℕ) ⊆ tail f (bound s)) : s.Rich S := by
  induction S using Finset.induction_on_max with
  | empty => exact Seed.empty _
  | insert p S w ih =>
    obtain ⟨j,h,rfl⟩ := i (mem_insert_self p S)
    have g : (↑S : Set ℕ) ⊆ tail f (bound s) := fun _ h => i (mem_insert_of_mem h)
    have v := ih g
    have d := a.long (s:=s) h
    obtain ⟨b,u⟩ := Long.all_shifts (Nat.factorial_pos _) d
    constructor
    · intro q e
      rcases mem_insert.mp e with rfl|m
      · exact ⟨d.1,d.2.2.2.1,b⟩
      exact v.1 _ m
    intro t x
    obtain ⟨k,l⟩ := v.2 t (fun _ e => x _ (mem_insert_of_mem e))
    obtain ⟨r,y⟩ := u k _ (x _ (mem_insert_self _ _))
    refine ⟨k+(f j).factorial*r,?_⟩
    intro q e
    rcases mem_insert.mp e with rfl|m
    · exact y
    exact (l q m).add (v.1 q m).2.2 (dvd_mul_of_dvd_left (earlier a (g m) (w q m)) _)

theorem grid (a : Universal f) (op : Stable P) (i : (↑S : Set ℕ) ⊆ tail f (bound s))
    (t : ℕ → ℤ) (x : ∀ p ∈ S, (t p:ZMod p)≠0) (bad : Finset ℚ) :
    Grid n (fun A B C D => P A B C D ∧ Checks S t A B C D ∧
      More S t A B C D ∧ Free bad A C) :=
  (rich (s:=s) a i).grid op t x bad

#print axioms rich
#print axioms grid

end ThreeCubesResearch.Monitor
