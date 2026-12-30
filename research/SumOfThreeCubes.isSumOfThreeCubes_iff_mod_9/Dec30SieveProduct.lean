import Dec30SieveCost

/-! Combining local factors over a union of prime supports. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable (S : Finset ℕ)

variable (T U : Finset ℕ)

def modulus (S : Finset ℕ) := ∏ p ∈ S, p

def term (T : Finset ℕ) : Plane := ∏ p ∈ T, wave S p

def corr (T U : Finset ℕ) : Plane := guard S * term S T * term S U

theorem pad {A : Type*} [CommMonoid A] (v : S ⊆ T) (F : ℕ → A) :
    ∏ p ∈ T, (if p ∈ S then F p else 1) = ∏ p ∈ S, F p := by
  rw [←Finset.prod_subset v (f:=fun p => if p ∈ S then F p else 1)
    (fun p _ h => if_neg h)]
  exact prod_congr rfl fun p h => if_pos h

theorem corr_prod :
    corr S T U = ∏ p ∈ S ∪ T ∪ U, pairWeight S T U p := by
  have a : S ⊆ S ∪ T ∪ U := by intro p h; simp [h]
  have b : T ⊆ S ∪ T ∪ U := by intro p h; simp [h]
  have c : U ⊆ S ∪ T ∪ U := by intro p h; simp [h]
  unfold pairWeight mask takeWave
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,pad _ _ a,pad _ _ b,pad _ _ c]
  rfl

theorem corr_cycle : Cycle (modulus (S ∪ T ∪ U)) (corr S T U) := by
  rw [corr_prod]
  exact Cycle.prod (fun p _ => pair_cycle S T U p)

variable {S T U}

theorem Primes.pos (h : Primes S) : 0< modulus S :=
  prod_pos fun p i => (h p i).pos

theorem Primes.union (h : Primes S) (i : Primes T) : Primes (S ∪ T) := by
  intro p r
  exact (mem_union.mp r).elim (h p) (i p)

theorem modulus_union (h : Primes S) : modulus (S ∪ T) ≤ modulus S * modulus T := by
  have l : Primes (S ∩ T) := fun p i => h p (mem_inter.mp i).1
  have v : modulus (S ∪ T)*modulus (S ∩ T) = modulus S * modulus T :=
    Finset.prod_union_inter
  exact (Nat.le_mul_of_pos_right _ l.pos).trans_eq v

theorem corr_mean (a : Primes S) (b : Primes T) (c : Primes U) :
    mean (modulus (S ∪ T ∪ U)) (corr S T U) =
      ∏ p ∈ S ∪ T ∪ U, mean p (pairWeight S T U p) := by
  rw [corr_prod]
  exact mean_prod ((a.union b).union c) (fun p _ => pair_cycle S T U p)

#print axioms corr_mean
#print axioms corr_cycle

end

end ThreeCubesResearch.Sieve
