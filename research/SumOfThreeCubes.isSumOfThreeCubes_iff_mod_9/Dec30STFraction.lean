import Dec30STDirections

/-! A positive proportion of simultaneous cubes whenever each of the four products has a simple root. -/
namespace ThreeCubesResearch.ST

open Polynomial Finset Function NX.Step

set_option maxHeartbeats 1600000

variable {p k d e : ℕ} [hp : Fact p.Prime]

theorem fraction (u : 3*k+1=p) (n : 0< e) (q : 1000000*e^2< p)
    (s : Finset (ZMod p)) (f g : (ZMod p)[X]) (i : f.natDegree≤ e) (j : g.natDegree≤ e)
    (a : Simple p f) (b : Simple p g) (c : Simple p (f*g)) (d : Simple p (f*g^2))
    (h : ∀ x ∈ s, f.eval x≠0 ∧ g.eval x≠0) :
    25*s.card ≤ 24*p + 25*(successes k s f g).card := by
  have qa := bad_count u n q f (by omega) a s (fun x m => (h x m).1)
  have qb := bad_count u n q g (by omega) b s (fun x m => (h x m).2)
  have qc := bad_count u n q (f*g) (natDegree_mul_le.trans (by omega)) c s (by
    intro x m
    rw [eval_mul]
    exact mul_ne_zero (h x m).1 (h x m).2)
  have qd := bad_count u n q (f*g^2) (natDegree_mul_le.trans (by rw [natDegree_pow]; omega)) d s (by
    intro x m
    rw [eval_mul,eval_pow]
    exact mul_ne_zero (h x m).1 (pow_ne_zero _ (h x m).2))
  have r := four u s f g h
  omega

#print axioms fraction

end ThreeCubesResearch.ST
