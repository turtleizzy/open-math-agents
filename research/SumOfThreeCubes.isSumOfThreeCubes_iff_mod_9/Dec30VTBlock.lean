import Dec30VTPeriod

/-! Arbitrarily long blocks pass on an entire arithmetic progression of exponents. -/
namespace ThreeCubesResearch.VT

open Pell.Solution₁ Monitor

set_option maxHeartbeats 1800000

variable {n : ℤ} {q : Chart n} {f : ℕ → ℕ} {k t : ℕ}

namespace Chart.Path

variable (s : q.Path)

def Block (f : ℕ → ℕ) (k t a : ℕ) := ∀ i : ℕ, i<t → q.Hit (f (k+i+1)) (s.atIndex a)

theorem block (r : Universal f) (dp : 0<q.disc) (an : q.a≠0) (y : s.lower≤f k) (t : ℕ) :
    ∃ a : ℕ, ∀ j : ℕ, s.Block f k t (a+(f (k+t)).factorial*j) := by
  have service (i : ℕ) := s.service dp an (r.step (k+i))
    (y.trans (r.mono.monotone (Nat.le_add_right k i)))
  induction t with
  | zero => exact ⟨0,fun _ _ h => False.elim (by omega)⟩
  | succ t ih =>
    obtain ⟨a,h⟩ := ih
    obtain ⟨j,w⟩ := (service t).2 a
    let c := a+(f (k+t)).factorial*j
    have z : s.Block f k (t+1) c := by
      intro i l
      rcases lt_or_eq_of_le (show i≤t by omega) with u|u
      · exact h j i u
      subst i
      exact w
    refine ⟨c,?_⟩
    intro j i l
    have b := (r.step (k+i)).1.one_lt
    have u : f (k+i+1)≤ f (k+(t+1)) := r.mono.monotone (by omega)
    exact (service i).1 _ _
      (dvd_mul_of_dvd_left (Nat.dvd_factorial (by omega) (by omega)) _) (z i l)

theorem check {a : ℕ} (y : s.Block f k t a) :
    Match f k t q (q.U (s.atIndex a)) (s.atIndex a).y :=
  ⟨fun i hi => (y i hi).1.2,fun i hi => (y i hi).2.2⟩

theorem supply (r : Universal f) (dp : 0<q.disc) (an : q.a≠0) (y : s.lower≤f k)
    (t L : ℕ) :
    ∃ e : q.Unit, q.Qualifies e ∧ (L:ℤ) ≤ e.y ∧ Match f k t q (q.U e) e.y := by
  obtain ⟨a,v⟩ := s.block r dp an y t
  let j := a+(f (k+t)).factorial*L
  refine ⟨s.atIndex j,s.apply j,?_,s.check (v L)⟩
  have b := (grows s.e s.pos s.inc (s.first+s.step*j)).2
  refine le_trans ?_ b
  exact_mod_cast (show L ≤ s.first+s.step*j from
    (Nat.le_mul_of_pos_left L (Nat.factorial_pos _)).trans
      ((Nat.le_add_left _ a).trans ((Nat.le_mul_of_pos_left j s.stride).trans
        (Nat.le_add_left _ _))))

theorem solve (r : WT.Rapid f) {a : ℕ} (h : s.Block f k t a)
    (small : 9*2^k*WT.height (q.price (q.U (s.atIndex a)) (s.atIndex a).y) < 3^t) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  let e := s.atIndex a
  have z : q.Q (q.U e) e.y=1 := (q.norm _ _).trans e.prop
  exact detect r (s.apply a).1 z (s.check h) small

#print axioms block
#print axioms supply
#print axioms solve

end Chart.Path

end ThreeCubesResearch.VT
