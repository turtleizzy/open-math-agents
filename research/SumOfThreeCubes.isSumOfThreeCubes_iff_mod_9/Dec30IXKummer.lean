import Mathlib

/-! A lower bound on the degree of a radical when the only possible prime exponent is two. -/
namespace ThreeCubesResearch.IX.Binomial

open Polynomial IntermediateField
noncomputable section
variable {K : Type*} [Field K] {i a : K}

lemma sign_root (hi : i^2 = -1) (p : ℕ) (hp : p.Prime) :
    ∃ y : K, y^p = -1 := by
  by_cases h : p=2
  · exact ⟨i,h.symm ▸ hi⟩
  exact ⟨-1,by rw [(hp.odd_of_ne_two h).neg_pow, one_pow]⟩

theorem irreducible (hi : i^2 = -1) (r : ℕ) (hr : r ≠ 0)
    (ha : ∀ p : ℕ, p.Prime → p ∣ r → ∀ b : K, b^p ≠ a) :
    Irreducible (X^r-C a) := by
  induction r using induction_on_primes with
  | zero => exact False.elim (hr rfl)
  | one => simpa using Polynomial.irreducible_X_sub_C a
  | prime_mul p m hp ih =>
    have hm : m ≠ 0 := right_ne_zero_of_mul hr
    have hir := ih hm fun q hq hqm => ha q hq (dvd_mul_of_dvd_right hqm p)
    apply X_pow_mul_sub_C_irreducible hir
    intro E _ _ x hx
    have hxi : IsIntegral K x := by
      by_contra h
      exact (monic_X_pow_sub_C a hm).ne_zero (hx.symm.trans (minpoly.eq_zero h))
    apply X_pow_sub_C_irreducible_of_prime hp
    intro b hb
    obtain ⟨z,hz⟩ := sign_root hi p hp
    let d := (adjoin.powerBasis hxi).dim
    have ht : (Algebra.norm K b)^p = (-1)^d * -a := by
      rw [← map_pow,hb,← adjoin.powerBasis_gen hxi,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
        adjoin.powerBasis_gen,minpoly_gen,hx]
      simp [hm.symm,d]
    apply ha p hp (dvd_mul_right _ _) ((z^d*z) * Algebra.norm K b)
    rw [mul_pow,ht,mul_pow,←pow_mul,mul_comm d p,pow_mul,hz]
    calc
      _ = ((-1:K)^d * (-1)^d) * a := by ring
      _ = a := by rw [← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

variable {E : Type*} [Field E] [Algebra K E]

lemma exact_degree {x : E} {r : ℕ} (hr : r ≠ 0)
    (hir : Irreducible (X^r-C a)) (hx : x^r=algebraMap K E a) :
    (minpoly K x).natDegree=r := by
  have h : aeval x (X^r-C a) = 0 := by simp [hx]
  rw [← minpoly.eq_of_irreducible_of_monic hir h (monic_X_pow_sub_C _ hr), natDegree_X_pow_sub_C]

theorem degree (hi : i^2 = -1)
    (h4 : ∀ b : K, b^4 ≠ a)
    (ho : ∀ p : ℕ, p.Prime → Odd p → ∀ b : K, b^p ≠ a)
    {x : E} {r : ℕ} (hr : r ≠ 0) (hx : x^r=algebraMap K E a) :
    r ≤ 2*(minpoly K x).natDegree := by
  by_cases ha : ∀ p : ℕ, p.Prime → p ∣ r → ∀ b : K, b^p ≠ a
  · rw [exact_degree hr (irreducible hi r hr ha) hx];omega
  push Not at ha
  obtain ⟨p,hp,hpr,b,hb⟩ := ha
  have h2 : p=2 := by
    by_contra h
    exact ho p hp (hp.odd_of_ne_two h) b hb
  subst p
  obtain ⟨s,hs⟩ := hpr
  have hs0 : s≠0 := by omega
  have he : (x^s)^2=(algebraMap K E b)^2 := by
    rw [←pow_mul, mul_comm s 2, ←hs, hx, ← map_pow,hb]
  obtain ⟨c,hc,he'⟩ : ∃ c : K, c^2=a ∧ x^s=algebraMap K E c := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h | h
    · exact ⟨b,hb,h⟩
    exact ⟨-b,by rw [neg_sq,hb],by rw [map_neg,h]⟩
  have hi' : Irreducible (X^s-C c) := by
    apply irreducible hi s hs0
    intro q hq _ d hd
    by_cases hq2 : q=2
    · subst q
      exact h4 d (by rw [show 4=2*2 by decide,pow_mul,hd,hc])
    exact ho q hq (hq.odd_of_ne_two hq2) (d^2)
      (by rw [←pow_mul,mul_comm 2 q,pow_mul,hd,hc])
  rw [exact_degree hs0 hi' he',hs]

#print axioms irreducible
#print axioms degree

end

end ThreeCubesResearch.IX.Binomial
