import Dec30SieveOrthogonal

/-! A uniform estimate for a single correlation over an arbitrary rectangle. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable {S T U : Finset ℕ}

theorem guard_binary (S : Finset ℕ) (x : ℕ × ℕ) :
    guard S x=0 ∨ guard S x=1 := by
  rw [guard,Finset.prod_apply]
  by_cases h : ∀ p ∈ S, ¬p ∣ x.1 ∧ ¬p ∣ x.2
  · exact .inr (prod_eq_one fun p i => if_pos (h p i))
  push Not at h
  obtain ⟨p,i,u⟩ := h
  exact .inl (prod_eq_zero i (show clean p x=0 from if_neg (fun a => a.2 (u a.1))))

theorem term_bound (S : Finset ℕ) (b : Primes T) (x : ℕ × ℕ) :
    |term S T x| ≤ (modulus T:ℝ) := by
  rw [term,Finset.prod_apply,Finset.abs_prod,modulus,Nat.cast_prod]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    (fun p i => wave_abs S (b p i) x)

theorem corr_bound (b : Primes T) (c : Primes U)
    (l : modulus T≤ R) (r : modulus U≤ R) (x : ℕ × ℕ) :
    corr S T U x ≤ (R:ℝ)^2 := by
  have i : |term S T x| ≤ R := (term_bound S b x).trans (by exact_mod_cast l)
  have j : |term S U x| ≤ R := (term_bound S c x).trans (by exact_mod_cast r)
  rw [corr,Pi.mul_apply,Pi.mul_apply]
  rcases guard_binary S x with h|h
  · rw [h,zero_mul,zero_mul]
    exact sq_nonneg _
  rw [h,one_mul,sq]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul i j (abs_nonneg _) (by positivity)

def err (S : Finset ℕ) (R m n : ℕ) := ((m:ℝ)+n)*modulus S*R^4

theorem rect (a : Primes S) (b : Primes T) (c : Primes U)
    (l : modulus T≤ R) (r : modulus U≤ R) (m n : ℕ) :
    box m n (corr S T U) ≤
      (m:ℝ)*n*(if T=U then rho S ^ 2 * (3/(modulus T:ℝ)) else 0) + err S R m n := by
  have j : (modulus (S ∪ T ∪ U):ℝ) ≤ (modulus S:ℝ)*R*R := by
    exact_mod_cast (modulus_union (T:=U) (a.union b)).trans
      (Nat.mul_le_mul ((modulus_union a).trans (Nat.mul_le_mul_left _ l)) r)
  have e := orthogonal a b c
  apply (upper ((a.union b).union c).pos (corr_cycle S T U) e.1
    (sq_nonneg _) (corr_bound b c l r) m n).trans
  apply add_le_add (mul_le_mul_of_nonneg_left e.2 (by positivity))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j
    (show 0≤(m:ℝ)+n by positivity)) (sq_nonneg _)).trans ?_
  unfold err
  exact le_of_eq (by ring)

#print axioms rect

end

end ThreeCubesResearch.Sieve
