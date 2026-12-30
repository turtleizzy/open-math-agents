import Dec30SieveDetect

/-! An explicit upper bound on the logarithmic weight of shifted-product primes. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable {S T U : Finset ℕ}

def theta (A : Finset ℕ) : ℝ := ∑ p ∈ A, Real.log p

theorem weight_one (h : 1≤ R) : 1≤ weight R := by
  have i : 1 ∈ indices R := (index 1).mpr ⟨⟨le_rfl,h⟩,squarefree_one⟩
  have u (d : ℕ) (_ : d ∈ indices R) : 0 ≤ 1/(d:ℝ) := by positivity
  have v := single_le_sum (f:=fun d : ℕ => 1/(d:ℝ)) u i
  simpa [weight] using v

theorem count (h : 2≤ R) (a : Primes S) (m n : ℕ) {A : Finset ℕ}
    (g : ∀ p ∈ A, Ready S p ∧ R< p ∧ ∃ u v, u< m ∧ v< n ∧ u*v+1=p) :
    A.card*Real.log R ≤
      4*(3*(m:ℝ)*n*rho S^2 + ((m:ℝ)+n)*modulus S*R^6) := by
  have c := (energy_lower m n g).trans (energy_bound a R m n)
  have u := weight_one (R:=R) (by omega)
  have b : ((m:ℝ)+n)*modulus S*R^6 ≤ ((m:ℝ)+n)*modulus S*R^6 * weight R :=
    le_mul_of_one_le_right (by positivity) u
  have v : A.card * weight R ≤ 3*(m:ℝ)*n*rho S^2 + ((m:ℝ)+n)*modulus S*R^6 := by
    apply le_of_mul_le_mul_right _ (show 0< weight R by linarith)
    linarith only [b,c]
  have z := mul_le_mul_of_nonneg_left (weight_lower h) (Nat.cast_nonneg (α:=ℝ) A.card)
  linarith only [v,z]

theorem shifted (h : 2≤ R) (a : Primes S) (m n : ℕ) {A : Finset ℕ}
    (b : ∀ p ∈ A, p≤ R^16)
    (g : ∀ p ∈ A, Ready S p ∧ R< p ∧ ∃ u v, u< m ∧ v< n ∧ u*v+1=p) :
    theta A ≤ 64*(3*(m:ℝ)*n*rho S^2 + ((m:ℝ)+n)*modulus S*R^6) := by
  have r : ∀ p ∈ A, Real.log p ≤ 16*Real.log R := by
    intro p i
    have t : (0:ℝ)< p := by exact_mod_cast (g p i).1.1.pos
    apply (Real.log_le_log t (show (p:ℝ)≤(R:ℝ)^16 by exact_mod_cast b p i)).trans
    rw [Real.log_pow]
    norm_num
  unfold theta
  refine (sum_le_sum r).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith only [count h a m n g]

#print axioms count
#print axioms shifted

end

end ThreeCubesResearch.Sieve
