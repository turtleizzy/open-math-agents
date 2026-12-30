import Dec30STBad

/-! Four ways of combining two cubic labels detect simultaneous success. -/
namespace ThreeCubesResearch.ST

open Polynomial Finset Function NX.Step

set_option maxHeartbeats 1600000

variable {p k d e : ℕ} [hp : Fact p.Prime]

theorem not_square {F : Type*} [Field F] {x : F} (i : x^3=1) (h : x≠1) : x^2≠1 := by
  intro e
  apply h
  linear_combination i-x*e

theorem score {F : Type*} [Field F] [DecidableEq F] {x y : F} (j : y^3=1) :
    (3:ℕ) ≤ (if x≠1 then 1 else 0) + (if y≠1 then 1 else 0) +
      (if x*y≠1 then 1 else 0) + (if x*y^2≠1 then 1 else 0) +
      3*(if x=1 ∧ y=1 then 1 else 0) := by
  by_cases a : x=1
  · by_cases b : y=1
    · simp [a,b]
    simp [a,b,not_square j b]
  by_cases b : y=1
  · simp [a,b]
  have h : x*y≠1 ∨ x*y^2≠1 := by
    by_contra! e
    apply b
    linear_combination e.2 - y*e.1
  rcases h with d|d <;> simp [a,b,d]

noncomputable def successes (k : ℕ) (s : Finset (ZMod p)) (f g : (ZMod p)[X]) :=
  s.filter (fun x => (f.eval x)^k=1 ∧ (g.eval x)^k=1)

theorem four (u : 3*k+1=p) (s : Finset (ZMod p)) (f g : (ZMod p)[X])
    (h : ∀ x ∈ s, f.eval x≠0 ∧ g.eval x≠0) :
    3*s.card ≤ (misses k s f).card + (misses k s g).card +
      (misses k s (f*g)).card + (misses k s (f*g^2)).card + 3*(successes k s f g).card := by
  have l := Finset.sum_le_sum (s:=s) fun x r =>
    score (x:=(f.eval x)^k) (unity u (h x r).2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    smul_eq_mul,Finset.sum_boole,Nat.cast_id] at l
  simpa only [successes, misses, eval_mul, mul_pow, eval_pow, ← pow_mul,
    show 2*k=k*2 by omega,Nat.mul_comm s.card] using l

#print axioms four

end ThreeCubesResearch.ST
