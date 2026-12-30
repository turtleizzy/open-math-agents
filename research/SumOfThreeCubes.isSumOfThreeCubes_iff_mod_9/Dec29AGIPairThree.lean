import Mathlib

/-! Algebraic pieces of the cubic polynomial pair-sum obstruction.
See Dec29AGIPairThree.md for the geometric and valuation-theoretic arguments. -/
namespace ThreeCubesResearch.AGI.PairThree

set_option maxHeartbeats 1200000

variable {K : Type*} [Field K]

theorem coverIdentity (x y z n S w u : K)
    (hs : x+y=S) (hw : S^3*w^6=S^3-4*n)
    (hu : u^2= -3) (hf : x^3+y^3+z^3=n) :
    (u*(x-y))^2*S=S^3*w^6+4*z^3 := by
  rw [mul_pow,hu,hw,← hs]
  linear_combination -4 * hf

theorem firstMap (u w : K) (hw : w^6=1-4*u^3) :
    1=w^6+4*u^3 := by
  rw [hw]
  ring

theorem secondMap (u w : K) (hw : w^6=1-4*u^3) :
    (1-2*u^3)^2=w^6+4*(u^2)^3 := by
  rw [hw]
  ring

theorem quadraticQuotient (r w i a : K)
    (hw : w^6=1-4*r^2) (hi : i^2= -1) (ha : a^3= -(1/4)) (h4 : (4:K) ≠ 0) :
    (i*(2*r))^2=w^6+4*a^3 := by
  rw [mul_pow,hi,hw,ha]
  field_simp
  ring

theorem leafChange (V b ξ s : K) (hξ : ξ^2=V^3+b*V+1)
    (hs : s^6=1+b*V) (h : s ≠ 0) :
    (ξ/s^3)^2=(V/s^2)^3+1 := by
  field_simp
  linear_combination hξ - hs

theorem leafNode (δ r t b : K) (hrt : r*t=δ) :
    (r^2)^3+b*δ^4*r^2+δ^6 = r^6*(1+b*t^4+t^6) := by
  rw [← hrt]
  ring

open Polynomial

lemma linearCoprime {x y : K} (h : x ≠ y) :
    IsCoprime (X-C x) (X-C y) := by
  refine ⟨C ((y-x)⁻¹), - C ((y-x)⁻¹), ?_⟩
  calc
    _ = C ((y-x)⁻¹ * (y-x)) := by rw [map_mul,map_sub]; ring
    _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr h.symm), map_one]

lemma dropMultiplicity {P : K[X]} {a b : K} {m : ℕ}
    (h : (X-C a)^(m+1) ∣ P-C b) :
    (X-C a)^m ∣ derivative P := by
  obtain ⟨Q,hQ⟩ := h
  have hh := congrArg derivative hQ
  rw [derivative_sub,derivative_C,sub_zero,derivative_mul,derivative_pow,
    Nat.add_sub_cancel,pow_succ] at hh
  rw [hh]
  exact dvd_add (((dvd_mul_left _ _).mul_right _).mul_right _)
    ((dvd_mul_right _ _).mul_right _)

lemma smallDegree {P : K[X]} (h : derivative P = 0)
    (hchar : ∀ k : ℕ, 0 < k → k ≤ P.natDegree → (k:K) ≠ 0) :
    P = C (P.coeff 0) := by
  apply eq_C_of_natDegree_eq_zero
  by_contra hdeg
  have hc := congrArg (fun Q : K[X] => Q.coeff (P.natDegree - 1)) h
  change (derivative P).coeff _ = coeff 0 _ at hc
  have hpo := Nat.pos_of_ne_zero hdeg
  rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hpo, coeff_zero] at hc
  exact (leadingCoeff_ne_zero.mpr (show P ≠ 0 by intro hP; simp [hP] at hdeg))
    ((mul_eq_zero.mp hc).resolve_right (hchar _ hpo le_rfl))

/-- Hermite interpolation obstruction at arbitrary distinct simple centers. -/
theorem interpolation {d m : ℕ} (P : K[X]) (a b : Fin d → K)
    (ha : Function.Injective a) (hd : P.natDegree ≤ d*m)
    (hchar : ∀ k : ℕ, 0 < k → k ≤ d*m → (k : K) ≠ 0)
    (h : ∀ i, (X-C (a i))^(m+1) ∣ P-C (b i)) :
    ∀ i j, b i = b j := by
  have hprod : ∏ i : Fin d, (X-C (a i))^m ∣ derivative P := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact (linearCoprime (ha.ne hij)).pow
    · intro i _
      exact dropMultiplicity (h i)
  have hh : derivative P = 0 := by
    by_contra hP
    have hle := natDegree_le_of_dvd hprod hP
    rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at hle
    simp [natDegree_pow] at hle
    by_cases h0 : P.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h0,derivative_C] at hP
      exact hP rfl
    · exact (not_le_of_gt (natDegree_derivative_lt h0)) (hd.trans hle)
  have hc := smallDegree hh (fun k hk hkp => hchar k hk (hkp.trans hd))
  have he (i : Fin d) : b i = P.coeff 0 := by
    obtain ⟨Q,hQ⟩ := h i
    have heq := congrArg (eval (a i)) hQ
    rw [hc] at heq
    simp at heq
    exact (sub_eq_zero.mp heq).symm
  exact fun i j => (he i).trans (he j).symm

#print axioms coverIdentity
#print axioms firstMap
#print axioms secondMap
#print axioms quadraticQuotient
#print axioms leafChange
#print axioms leafNode
#print axioms interpolation

end ThreeCubesResearch.AGI.PairThree
