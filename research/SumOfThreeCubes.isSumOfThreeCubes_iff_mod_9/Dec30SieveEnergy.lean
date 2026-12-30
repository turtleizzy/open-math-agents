import Dec30SieveRectangle
import Dec30SieveHarmonic

/-! The averaged square of the sieve signal on a rectangle. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable {S T U : Finset ℕ}

def signal (S : Finset ℕ) (R : ℕ) : Plane :=
  ∑ d ∈ indices R, term S d.primeFactors

def energy (S : Finset ℕ) (R : ℕ) : Plane :=
  guard S * signal S R * signal S R

theorem box_sum (m n : ℕ) (A : Finset ℕ) (F : ℕ → Plane) :
    box m n (∑ d ∈ A, F d) = ∑ d ∈ A, box m n (F d) := by
  unfold box
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm (s:=A)]
  exact sum_congr rfl fun x _ => sum_comm

theorem expand (S : Finset ℕ) (m n R : ℕ) :
    box m n (energy S R) =
      ∑ i ∈ indices R, ∑ j ∈ indices R, box m n (corr S i.primeFactors j.primeFactors) := by
  have h : guard S * signal S R = ∑ i ∈ indices R, guard S * term S i.primeFactors := by
    rw [signal, Finset.mul_sum]
  rw [energy,h,Finset.sum_mul,box_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [signal,Finset.mul_sum,box_sum]
  rfl

theorem factors (i : ℕ) : Primes i.primeFactors := fun _ h => Nat.prime_of_mem_primeFactors h

theorem recovers (hi : i ∈ indices R) : modulus i.primeFactors=i :=
  Nat.prod_primeFactors_of_squarefree ((index _).mp hi).2

theorem entry (a : Primes S) (hi : i ∈ indices R) (hj : j ∈ indices R) (m n : ℕ) :
    box m n (corr S i.primeFactors j.primeFactors) ≤
      (if j=i then 3*(m:ℝ)*n*rho S^2*(1/i) else 0) + err S R m n := by
  have t := recovers hi
  have w := recovers hj
  have e : i.primeFactors = j.primeFactors ↔ j=i := by
    refine ⟨fun h => w.symm.trans ((congrArg modulus h.symm).trans t),?_⟩
    rintro rfl
    rfl
  have x := rect a (factors i) (factors j) (t.le.trans ((index _).mp hi).1.2)
    (w.le.trans ((index _).mp hj).1.2) m n
  refine x.trans (le_of_eq ?_)
  simp only [t,e]
  split <;> ring

theorem energy_bound (a : Primes S) (R m n : ℕ) :
    box m n (energy S R) ≤ 3*(m:ℝ)*n*rho S^2*weight R +
      ((m:ℝ)+n)*modulus S*R^6 := by
  rw [expand]
  apply (sum_le_sum (fun i hi => sum_le_sum (fun j hj => entry a hi hj m n))).trans
  have u (i : ℕ) (hi : i ∈ indices R) :
      ∑ j ∈ indices R, ((if j=i then 3*(m:ℝ)*n*rho S^2*(1/i) else 0) + err S R m n) =
       3*m*n*rho S^2*(1/i)+(indices R).card*err S R m n := by
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos hi,Finset.sum_const,nsmul_eq_mul]
  rw [sum_congr rfl u,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  have i : ((indices R).card:ℝ) ≤ R := by exact_mod_cast index_count R
  rw [←mul_assoc,err]
  refine (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) i)
    (show 0≤((m:ℝ)+n)*modulus S*R^4 by positivity)).trans ?_
  exact le_of_eq (by ring)

#print axioms energy_bound

end

end ThreeCubesResearch.Sieve
