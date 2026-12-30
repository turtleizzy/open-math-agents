import Dec30NXBGrid

/-! Lifting square roots of 465 through every prime power in the support criterion. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Binary

def PrimeClass (p : ℕ) : Prop := p%3=2 ∧ p≠5 ∧ ∃ x : ℤ, (p:ℤ)∣x^2-465

theorem at_two (n : ℕ) : ∃ x : ℤ, 2^n∣x^2-465 := by
  suffices h : ∀ k : ℕ, ∃ x : ℤ, 2^(k+3)∣x^2-465 by
    obtain ⟨x,a⟩ := h n
    exact ⟨x,(pow_dvd_pow _ (by omega : n≤n+3)).trans a⟩
  intro k
  induction k with
  | zero => exact ⟨1,by decide⟩
  | succ k ih =>
    obtain ⟨x,a⟩ := ih
    obtain ⟨m,r⟩ : 8∣x^2-465 := (pow_dvd_pow (2:ℤ) (by omega : 3≤k+3)).trans a
    have i : 2∣1-x^2+2*m*x^2 := by rw [mul_assoc];omega
    refine ⟨x-4*m*x,?_⟩
    rw [show k+1+3=k+3+1 by omega,pow_succ,show (x-4*m*x)^2-465=
      (x^2-465)*(1-x^2+2*m*x^2) by linear_combination x^2*(1-2*m)*r]
    exact mul_dvd_mul a i

theorem lift {p : ℕ} (hp : p.Prime) (j : PrimeClass p) (n : ℕ) :
    ∃ x : ℤ, (p:ℤ)^n∣x^2-465 := by
  by_cases t : p=2
  · subst p;simpa using at_two n
  have cp : IsCoprime 930 (p:ℤ) := by
    suffices h : p.Coprime 930 by
      exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using h.symm)
    rw [hp.coprime_iff_not_dvd,show (930:ℕ)=2*3*5*31 by decide]
    simp only [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 31)]
    have := j.1
    have := j.2.1
    omega
  obtain ⟨s,z,v⟩ := cp
  obtain ⟨a,e⟩ := j.2.2
  suffices h : ∀ k : ℕ, ∃ x : ℤ, (p:ℤ)^(k+1) ∣ x^2-465 by
    obtain ⟨x,q⟩ := h n
    exact ⟨x,(pow_dvd_pow _ (by omega : n≤n+1)).trans q⟩
  intro k
  induction k with
  | zero => exact ⟨a,by simpa using e⟩
  | succ k ih =>
    obtain ⟨x,t⟩ := ih
    let u := x^2-465
    have l : (p:ℤ)∣u := (dvd_pow_self _ (by omega : k+1≠0)).trans t
    have b : (p:ℤ)∣1-2*s*x^2+s^2*x^2*u := by
      obtain ⟨m,r⟩ := l
      refine ⟨z+(s^2*x^2-2*s)*m,?_⟩
      unfold u at r ⊢
      linear_combination -v+(s^2*x^2-2*s)*r
    refine ⟨x-s*x*u,?_⟩
    rw [pow_succ,show (x-s*x*u)^2-465=(x^2-465)*(1-2*s*x^2+s^2*x^2*u) by unfold u;ring]
    exact mul_dvd_mul t b

#print axioms at_two
#print axioms lift
end Toric.Binary

end ThreeCubesResearch.NX
