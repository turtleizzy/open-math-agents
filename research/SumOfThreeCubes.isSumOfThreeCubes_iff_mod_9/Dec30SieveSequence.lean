import Dec30SieveSupply

/-! Every nonvanishing sequence of at most exponential size gives a sparse exceptional relation. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable {S T U : Finset ℕ}

variable {L M : ℕ}

variable {C K B : ℕ} {J : ℝ} {E : ℕ → ℕ → Prop}

theorem prime_product {A : Finset ℕ} (h : ∀ p ∈ A, Nat.Prime p ∧ p ∣ n) (z : 0< n) :
    modulus A ≤ n := by
  have v : A ⊆ n.primeFactors := fun p hp =>
    (Nat.mem_primeFactors_of_ne_zero z.ne').mpr (h p hp)
  apply le_trans _ (Nat.le_of_dvd z (Nat.prod_primeFactors_dvd n))
  exact Finset.prod_le_prod_of_subset_of_one_le' v
    (fun p i _ => (Nat.prime_of_mem_primeFactors i).one_le)

theorem seq_rare (F : ℕ → ℕ) (w : 1≤ B)
    (h : ∀ j, 0< j → 0< F j ∧ F j≤ B^j) :
    Rare (fun p j => p ∣ F j) (Real.log B) := by
  refine ⟨Real.log_nonneg (by exact_mod_cast w),?_⟩
  intro A D i
  let G := ∏ j ∈ Icc 1 D, F j
  have t : 0< G := prod_pos (fun j b => (h j (mem_Icc.mp b).1).1)
  have a (p : ℕ) (k : p ∈ A) : p.Prime ∧ p ∣ G := by
    obtain ⟨e,j,u,v,d⟩ := i p k
    exact ⟨e,d.trans (dvd_prod_of_mem F (mem_Icc.mpr ⟨u,v⟩))⟩
  have b : G ≤ B^(D^2) := by
    have l (j : ℕ) (v : j ∈ Icc 1 D) : F j≤ B^D :=
      (h j (mem_Icc.mp v).1).2.trans (Nat.pow_le_pow_right w (mem_Icc.mp v).2)
    exact (prod_le_prod' l).trans_eq (by simp [←pow_mul,sq])
  have u := (prime_product a t).trans b
  have m : ∀ p ∈ A, (p:ℝ)≠0 := fun p k => by exact_mod_cast (a p k).1.ne_zero
  have n : 0< modulus A := prod_pos (fun p k => (a p k).1.pos)
  have r := Real.log_le_log (by exact_mod_cast n : (0:ℝ)< modulus A)
    (by exact_mod_cast u : (modulus A:ℝ)≤(B:ℝ)^(D^2))
  rw [modulus,Nat.cast_prod,Real.log_prod m,Real.log_pow,Nat.cast_pow,mul_comm] at r
  exact r

theorem sequence_prime (F : ℕ → ℕ) (w : 1≤ B)
    (h : ∀ j, 0< j → 0< F j ∧ F j≤ B^j) (u : 0< L) (C D : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ D< p ∧ (p:ZMod L)=1 ∧
      ∀ j : ℕ, j ∣ p-1 → p ∣ F j → C^2*p < j^2 :=
  long_divisors u (seq_rare F w h) C D

#print axioms sequence_prime

end

end ThreeCubesResearch.Sieve
