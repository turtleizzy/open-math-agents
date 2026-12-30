import Dec30MonitorTail
import Dec30NXTorCriterion

/-! Testing the rational cube class at all primes of any one tail recovers an integer solution. -/
namespace ThreeCubesResearch.Monitor

open Finset PellGrid CubeDetect NX.Toric
open scoped Classical

set_option maxHeartbeats 1800000

variable {p B j : ℕ} {n m : ℤ} {P : Test}

open PellGrid.Seed

variable {f : ℕ → ℕ} {s : Seed n P} {S : Finset ℕ}

variable {a b c d : ℤ}

theorem untrivial (v : ¬Trivial a b) (l : b≠0) : Noncube (a*b^2) := by
  intro z e
  apply v
  have bn : (b:ℚ)≠0 := by exact_mod_cast l
  refine ⟨z/b,?_⟩
  push_cast at e
  field_simp
  linear_combination -e

theorem common_cube (h : p.Prime) {t : ℤ} (i : PellGrid.Cube p (t*a))
    (k : PellGrid.Cube p (t*b)) : ∃ y : ZMod p, y^3=a*b^2 := by
  let : Fact p.Prime := ⟨h⟩
  obtain ⟨x,xn,e⟩ := i
  obtain ⟨z,_,u⟩ := k
  rw [Int.cast_mul] at e u
  have v := left_ne_zero_of_mul (e.trans_ne (pow_ne_zero _ xn))
  refine ⟨x*z^2/(t:ZMod p),?_⟩
  rw [div_pow,mul_pow,show (z^2)^3=(z^3)^2 by ring,←e,←u]
  field_simp

def Same (f : ℕ → ℕ) (k : ℕ) (a b : ℤ) :=
  ∀ p ∈ tail f k, ∃ t : ℤ, PellGrid.Cube p (t*a) ∧ PellGrid.Cube p (t*b)

theorem Universal.trivial (r : Universal f) {k : ℕ} (h : Same f k a b) (l : b≠0) :
    Trivial a b := by
  by_contra v
  obtain ⟨j,w,t⟩ := r.tests _ (untrivial v l) k
  have i : f (j+1) ∈ tail f k := ⟨j,w,rfl⟩
  obtain ⟨u,q,z⟩ := h _ i
  obtain ⟨y,e⟩ := common_cube (r.primes i).1 q z
  apply t y
  push_cast
  exact e

theorem Universal.solves (r : Universal f) {k : ℕ} (h : Same f k a c)
    (y : Mixed n a b c d) : ∃ x y z : ℤ, x^3+y^3+z^3=n :=
  PellGrid.solves y (r.trivial h (y.row.nz y.dn).2.2)

#print axioms Universal.trivial
#print axioms Universal.solves

end ThreeCubesResearch.Monitor
