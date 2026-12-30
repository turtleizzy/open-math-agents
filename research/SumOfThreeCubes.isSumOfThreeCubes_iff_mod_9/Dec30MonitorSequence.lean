import Dec30MonitorBlock
import Mathlib.Data.Nat.Pairing

/-! An increasing sequence of primes, testing every noncube infinitely often. -/
namespace ThreeCubesResearch.Monitor

open Finset PellGrid CubeDetect NX.Toric
open scoped Classical

set_option maxHeartbeats 1800000

variable {p B j : ℕ} {n m : ℤ} {P : Test}

structure Universal (f : ℕ → ℕ) : Prop where
  mono : StrictMono f
  step : ∀ j : ℕ, Strong (f j) (f (j+1))
  tests : ∀ m : ℤ, Noncube m → ∀ k : ℕ, ∃ j : ℕ, k≤ j ∧
    ∀ y : ZMod (f (j+1)), y^3≠m

theorem universal_exists : ∃ f : ℕ → ℕ, Universal f := by
  choose g u using extend
  let E := Equiv.intEquivNat
  let m (k : ℕ) := E.symm (Nat.unpair k).1
  let f : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) 1 (fun k a => g a (m k))
  have a (k : ℕ) : Strong (f k) (f (k+1)) := (u (f k) (m k)).1
  refine ⟨f,strictMono_nat_of_lt_succ fun k => (a k).2.1,a,?_⟩
  intro z h k
  let j := Nat.pair (E z) k
  have e : m j=z := by simp [m,j]
  refine ⟨j,Nat.right_le_pair _ _,?_⟩
  have t : Noncube (m j) := e.symm ▸ h
  intro y
  rw [←e]
  exact (u (f j) (m j)).2 t y

variable {f : ℕ → ℕ}

def tail (f : ℕ → ℕ) (k : ℕ) := {p : ℕ | ∃ j, k≤ j ∧ f (j+1)=p}

theorem Universal.infinite (a : Universal f) (k : ℕ) : (tail f k).Infinite := by
  intro h
  obtain ⟨B,b⟩ := h.bddAbove
  have t : B+k+1≤ f (B+k+1) := a.mono.id_le _
  have w := b (show f (B+k+1) ∈ tail f k from ⟨B+k,by omega,rfl⟩)
  omega

theorem Universal.primes (a : Universal f) {k : ℕ} (i : p ∈ tail f k) :
    Nat.Prime p ∧ p%3=1 := by
  obtain ⟨j,_,rfl⟩ := i
  obtain ⟨h,_,_,b,_⟩ := a.step j
  exact ⟨h,by have := h.two_le;omega⟩

#print axioms universal_exists
#print axioms Universal.infinite

end ThreeCubesResearch.Monitor
