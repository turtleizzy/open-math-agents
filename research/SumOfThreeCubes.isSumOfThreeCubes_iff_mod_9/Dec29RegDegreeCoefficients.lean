import Dec29MapThreeGlobal
import Mathlib.Algebra.BigOperators.Associated

/-! Coefficient weights at one prime and the size of the resulting exceptional set. -/
namespace ThreeCubesResearch.RegDegree

theorem strict_weight {a b n : ℤ} {D j : ℕ}
    (hb : ¬3 ∣ b) (hD : 3 ∣ b-(D:ℤ)*a)
    (hi : 0 ≤ 3*n+(j:ℤ)*a-b) (h : j%3 ≠ D%3) :
    0 < 3*n+(j:ℤ)*a-b := by
  have h3 := Nat.prime_iff_prime_int.mp Nat.prime_three
  have ha : ¬3 ∣ a := by
    intro he
    apply hb
    simpa using dvd_add hD (dvd_mul_of_dvd_right he (D:ℤ))
  by_contra he
  have hz : 3*n+(j:ℤ)*a-b=0 := by omega
  have hdiv : (3:ℤ) ∣ ((j:ℤ)-D)*a := by
    obtain ⟨t,ht⟩ := hD
    refine ⟨t-n,?_⟩
    linear_combination ht + hz
  have hm := (h3.dvd_or_dvd hdiv).resolve_right ha
  omega

theorem scale_coefficient {K : Type*} [Field K] {z A : K} {j D : ℕ}
    (hz : z^3=1) (hn : z ≠ 1) (hA : A≠0)
    (h : z^j*A=z^D*A) : j%3=D%3 := by
  have red (k : ℕ) : z^k=z^(k%3) := by
    calc z^k = z^(k%3+3*(k/3)) := by rw [Nat.mod_add_div]
         _ = _ := by rw [pow_add,pow_mul,hz,one_pow,mul_one]
  have hz2 : z^2 ≠ 1 := by
    intro hh
    rw [show z^3=z*z^2 by ring,hh,mul_one] at hz
    exact hn hz
  have hz1 : z^2≠z := by
    intro hh
    rw [show z^3=z*z^2 by ring,hh,← pow_two,hh] at hz
    exact hn hz
  have he := mul_right_cancel₀ hA h
  rw [red j,red D] at he
  rcases show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega with a|a|a <;>
    rcases show D%3=0 ∨ D%3=1 ∨ D%3=2 by omega with b|b|b <;>
    simp [a,b,hz1,hz2,hn,Ne.symm hz1,Ne.symm hz2,Ne.symm hn] at he ⊢

/-- The two specializations at the levels three and nine. -/
theorem uniform_degree {D m : ℕ} (hn : ¬3 ∣ D)
    (h : ∀ a : ℕ, a≤2 → (a*D)%3=2 → a=2 ∧ ¬3 ∣ D*m) :
    D%3=1 ∧ ¬3 ∣ D*m := by
  have h1 := h 1 (by decide)
  rw [one_mul] at h1
  have hD : D%3=1 := by omega
  exact ⟨hD,(h 2 (by decide) (by rw [Nat.mul_mod,hD])).2⟩

theorem degree_lower {D m : ℕ} {s : Finset ℕ}
    (hd : D≠0) (hm : m≠0) (he : m^2≤D)
    (sp : ∀ p ∈ s, p.Prime) (sf : ∀ p ∈ s, p ∣ D*m) :
    (∏ p ∈ s, p)^2 ≤ D^3 := by
  have h := Finset.prod_primes_dvd (D*m)
    (fun p hp => Nat.prime_iff.mp (sp p hp)) sf
  calc
    _ ≤ (D*m)^2 := Nat.pow_le_pow_left (Nat.le_of_dvd
      (Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hm)) h) 2
    _ = D^2*m^2 := mul_pow _ _ _
    _ ≤ D^2*D := Nat.mul_le_mul_left _ he
    _ = D^3 := by ring

#print axioms strict_weight
#print axioms scale_coefficient
#print axioms uniform_degree
#print axioms degree_lower

end ThreeCubesResearch.RegDegree
