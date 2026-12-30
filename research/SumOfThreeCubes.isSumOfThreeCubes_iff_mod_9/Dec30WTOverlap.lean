import Dec30WTMatches

/-! The detecting support of a toric row lies among primes shared by at least two entries. -/
namespace ThreeCubesResearch.WT

open Finset CubeDetect Monitor AP
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {M C ε : ℝ} {U T : Finset ℤ} {E W : ℤ → ℝ} {p k j : ℕ} {m : ℤ}

variable {i r s t a b : ℕ} {V : Finset (ℕ × ℕ)}

open NX.Toric

variable {f : ℕ → ℕ} {A B C' D G n : ℤ}

def ordAt (p : ℕ) (m : ℤ) := m.natAbs.factorization p

theorem ord_mul (p : ℕ) (a : A≠0) (b : B≠0) :
    ordAt p (A*B)=ordAt p A+ordAt p B := by
  simp only [ordAt,Int.natAbs_mul,Nat.factorization_mul (Int.natAbs_ne_zero.mpr a)
    (Int.natAbs_ne_zero.mpr b),Finsupp.add_apply]

theorem ord_pow (p : ℕ) (A : ℤ) (r : ℕ) : ordAt p (A^r)=r*ordAt p A := by
  simp only [ordAt,Int.natAbs_pow,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

theorem counts (a : Row n A B C' D) (d : D≠0) (p : ℕ) :
    ordAt p A+ordAt p B+ordAt p C'=3*ordAt p D := by
  obtain ⟨u,v,w⟩ := a.nz d
  rw [←ord_mul p u v,←ord_mul p (mul_ne_zero u v) w,a.cube,ord_pow]

theorem terms (a : Row n A B C' D) (d : D≠0) (i : p ∈ support (A*B^2)) :
    p ∣ D.natAbs ∧ p ∣ (A*B).natAbs ∧ p ∣ (B*C').natAbs ∧ p ∣ (C'*A).natAbs := by
  obtain ⟨u,v,w⟩ := a.nz d
  have e : ¬ 3 ∣ ordAt p (A*B^2) := (mem_filter.mp i).2
  rw [ord_mul _ u (pow_ne_zero _ v),ord_pow] at e
  have l := counts a d p
  have y :
      ordAt p D≠0 ∧ ordAt p (A*B)≠0 ∧ ordAt p (B*C')≠0 ∧ ordAt p (C'*A)≠0 := by
    rw [ord_mul _ u v,ord_mul _ v w,ord_mul _ w u]
    omega
  exact ⟨Nat.dvd_of_factorization_pos y.1,Nat.dvd_of_factorization_pos y.2.1,
    Nat.dvd_of_factorization_pos y.2.2.1,Nat.dvd_of_factorization_pos y.2.2.2⟩

def overlap (A B C' : ℤ) :=
  Nat.gcd (A*B).natAbs (Nat.gcd (B*C').natAbs (C'*A).natAbs)

theorem shared (a : Row n A B C' D) (d : D≠0) :
    volume (A*B^2) ∣ D.natAbs ∧ volume (A*B^2) ∣ overlap A B C' := by
  have v (R : ℕ) (r : R≠0) (h : ∀ p ∈ support (A*B^2), p ∣ R) :
      volume (A*B^2) ∣ R := by
    refine (Finset.prod_dvd_prod_of_subset _ _ (fun x => x) ?_).trans (Nat.prod_primeFactors_dvd R)
    intro p i
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp i).1,h _ i,r⟩
  obtain ⟨x,y,z⟩ := a.nz d
  refine ⟨v _ (Int.natAbs_ne_zero.mpr d) (fun _ i => (terms a d i).1),Nat.dvd_gcd ?_
    (Nat.dvd_gcd ?_ ?_)⟩
  · exact v _ (Int.natAbs_ne_zero.mpr (mul_ne_zero x y)) (fun _ i => (terms a d i).2.1)
  · exact v _ (Int.natAbs_ne_zero.mpr (mul_ne_zero y z)) (fun _ i => (terms a d i).2.2.1)
  exact v _ (Int.natAbs_ne_zero.mpr (mul_ne_zero z x)) (fun _ i => (terms a d i).2.2.2)

#print axioms shared
end

end ThreeCubesResearch.WT
