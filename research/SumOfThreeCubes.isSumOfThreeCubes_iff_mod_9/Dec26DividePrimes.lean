import Dec26DivideTest
import Dec26Image63Minimum
import PrimeDirectionPairContent

/-! Classification of reduced coefficients by rational primes.
The split direction uses the Jacobi sums from the earlier reciprocity work. -/
namespace ThreeCubesResearch.NormDivision
open EisensteinResidual QuadraticAlgebra

def InertSquarefree (m : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ)∣m → p%3=2 ∧ ¬(p:ℤ)^2∣m

theorem inert_square {p : ℕ} (hp : p.Prime) (hi : p%3=2) {A : Eis}
    (h : (p:ℤ)∣A.norm) : (p:ℤ)^2∣A.norm := by
  rw [norm_formula] at h ⊢
  have pr := Nat.prime_iff_prime_int.mp hp
  have b : (p:ℤ)∣A.im := pr.dvd_of_dvd_pow (n:=2) (by
    simpa only [pow_one] using PrimeDirectionPairContent.inert_norm hp hi A.re A.im 1 (by
      rw [pow_one];exact h))
  have a : (p:ℤ)∣A.re := by
    apply pr.dvd_of_dvd_pow (n:=2)
    have t := dvd_mul_of_dvd_right b A.re
    have k := dvd_pow b (by decide : (2:ℕ)≠0)
    have f := dvd_sub h k
    rw [add_sub_cancel_right] at f
    exact (dvd_sub_left t).mp f
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  exact ⟨u^2-u*v+v^2,by rw [hu,hv];ring⟩

theorem reduced_iff (m : ℤ) : Reduced m ↔ InertSquarefree m := by
  constructor
  · intro h p hp hd
    have lt : 1<(p:ℤ) := by exact_mod_cast hp.one_lt
    refine ⟨?_,fun hs => ?_⟩
    · have h1 : p%3≠1 := by
        intro e
        obtain ⟨A,hA,_⟩ := PrimeImage.jacobi_generator hp e
        have := h A (hA.symm ▸ hd)
        omega
      have h0 : p%3≠0 := by
        intro e
        have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
          (Nat.dvd_of_mod_eq_zero e)
        subst p
        exact h.three hd
      omega
    · nlinarith [h.square hs]
  · intro h A ha
    by_contra bad
    have nn := norm_nonneg A
    have ne : A.norm.natAbs≠1 := by omega
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd ne
    have pd : (p:ℤ)∣A.norm := Int.natAbs_dvd_natAbs.mp (by simpa using d)
    obtain ⟨hi,ns⟩ := h p hp (dvd_trans pd ha)
    exact ns (dvd_trans (inert_square hp hi pd) ha)

theorem canonical_prime_test {R : ℤ} (hr : R≠0) :
    ∃! m : ℤ, InertSquarefree m ∧ ∃ A : Eis, R=m*A.norm := by
  simp only [← reduced_iff]
  exact canonical hr

#print axioms inert_square
#print axioms reduced_iff
#print axioms canonical_prime_test

end ThreeCubesResearch.NormDivision
