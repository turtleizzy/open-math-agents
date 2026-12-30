import Dec30SieveEnergy

/-! A prime shifted product larger than the sieve cutoff gives the maximal reference signal. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable {S T U : Finset ℕ}

def Ready (S : Finset ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ ∀ q ∈ S, ¬q ∣ p-1

theorem guard_of_ready {x : ℕ × ℕ} (a : Ready S (x.1*x.2+1)) :
    guard S x=1 := by
  rw [guard,Finset.prod_apply]
  apply prod_eq_one
  intro p h
  have v := a.2 p h
  rw [Nat.add_sub_cancel] at v
  exact if_pos ⟨fun i => v (dvd_mul_of_dvd_left i _),fun i => v (dvd_mul_of_dvd_right i _)⟩

theorem term_value (S : Finset ℕ) {x : ℕ × ℕ} (h : Nat.Prime (x.1*x.2+1))
    (c : R< x.1*x.2+1) (i : d ∈ indices R) : term S d.primeFactors x = 1/(d:ℝ) := by
  have j (r : ℕ) (m : r ∈ d.primeFactors) : wave S r x=1/(r:ℝ) := by
    have k := Nat.prime_of_mem_primeFactors m
    have l : r< x.1*x.2+1 :=
      (Nat.le_of_dvd ((index d).mp i).1.1 (Nat.dvd_of_mem_primeFactors m)).trans_lt
        (((index d).mp i).1.2.trans_lt c)
    have v : ¬r ∣ x.1*x.2+1 := by
      intro b
      exact l.ne ((Nat.prime_dvd_prime_iff_eq k h).mp b)
    simp [wave,flag,v]
  rw [term,Finset.prod_apply,prod_congr rfl j,Finset.prod_div_distrib,
    Finset.prod_const_one,←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree ((index d).mp i).2]

theorem energy_nonneg (S : Finset ℕ) (R : ℕ) (x : ℕ × ℕ) : 0 ≤ energy S R x := by
  rw [energy,Pi.mul_apply,Pi.mul_apply,mul_assoc,←sq]
  rcases guard_binary S x with i|i <;> rw [i] <;> positivity

theorem energy_value {x : ℕ × ℕ} (h : Ready S (x.1*x.2+1)) (c : R< x.1*x.2+1) :
    energy S R x=weight R ^ 2 := by
  have i : signal S R x=weight R := by
    rw [signal,Finset.sum_apply,weight]
    exact sum_congr rfl (fun _ m => term_value S h.1 c m)
  rw [energy,Pi.mul_apply,Pi.mul_apply,guard_of_ready h,i,sq,one_mul]

theorem energy_lower {A : Finset ℕ} (m n : ℕ)
    (g : ∀ p ∈ A, Ready S p ∧ R< p ∧ ∃ a b, a< m ∧ b< n ∧ a*b+1=p) :
    A.card * weight R ^ 2 ≤ box m n (energy S R) := by
  rw [show box m n (energy S R)=∑ x ∈ range m ×ˢ range n, energy S R x from (sum_product ..).symm]
  have i : ∑ _p ∈ A, weight R ^ 2 = A.card*weight R ^ 2 := by simp
  rw [←i]
  apply cover (fun x => x.1*x.2+1) _ (energy S R) (fun x _ => energy_nonneg _ _ x)
  intro p h
  obtain ⟨hp,a,u,v,iu,iv,rfl⟩ := g p h
  exact ⟨(u,v),mem_product.mpr ⟨mem_range.mpr iu,mem_range.mpr iv⟩,
    rfl,(energy_value (x:=(u,v)) hp a).ge⟩

#print axioms energy_lower

end

end ThreeCubesResearch.Sieve
