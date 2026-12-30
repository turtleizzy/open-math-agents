import Dec30STCount

/-! A bound uniform in the exponent, sufficient for two independent cubic labels. -/
namespace ThreeCubesResearch.ST

open Polynomial Finset Function NX.Step

set_option maxHeartbeats 1600000

variable {p k d e : ℕ} [hp : Fact p.Prime]

theorem parameters (n : 0< e) :
    145*e*(20000*e^2+50*e+145*e*(3*e)+1) < 3*(20000*e^2)*(50*e) := by
  have i : 0< e^3 := by positivity
  have j : e≤ e^2 := by nlinarith
  have l : e^2≤ e^3 := by simpa [pow_succ] using Nat.mul_le_mul_right e j
  nlinarith only [i,j,l]

theorem estimate (u : 3*k+1=p) (n : 0< e) (q : 1000000*e^2< p)
    (f : (ZMod p)[X]) (w : f.natDegree≤3*e) (j : Simple p f)
    (ε : ZMod p) (s : Finset (ZMod p))
    (h : ∀ x ∈ s, (f.eval x)^k=ε ∧ f.eval x≠0) :
    25*s.card ≤ 9*p := by
  have b : e≤ e^2 := by nlinarith
  have r := prime_count u (by omega) (parameters n) (by omega) f w j ε s h
  apply Nat.le_of_mul_le_mul_right _ n
  have c : 1000000*e^2< p*e := lt_of_lt_of_le q (Nat.le_mul_of_pos_right _ n)
  have m := congrArg (fun x => x*e) u
  nlinarith only [r,c,m,n]

#print axioms estimate

end ThreeCubesResearch.ST
