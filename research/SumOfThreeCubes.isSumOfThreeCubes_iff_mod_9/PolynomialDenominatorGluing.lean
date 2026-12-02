import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Int.Basic

/-! On a polynomial family with rational coefficients, local denominator
cancellation at its finitely many bad primes can be done simultaneously. -/
namespace ThreeCubesResearch.PolynomialDenominatorGluing
open Polynomial

private theorem eval_congr {m x y : ℤ} (f : ℤ[X]) (h : x≡y [ZMOD m]) :
    f.eval x≡f.eval y [ZMOD m] :=
  Int.modEq_iff_dvd.mpr ((Int.modEq_iff_dvd.mp h).trans (sub_dvd_eval_sub y x f))

private theorem combine {a b : ℕ} (cop : a.Coprime b) (t u : ℤ) :
    ∃ v : ℤ, v≡t [ZMOD (a:ℤ)] ∧ v≡u [ZMOD (b:ℤ)] := by
  obtain ⟨r,s,e⟩ : IsCoprime (a:ℤ) (b:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa)
  refine ⟨s*b*t+r*a*u,Int.modEq_iff_dvd.mpr ⟨r*(t-u),?_⟩,
    Int.modEq_iff_dvd.mpr ⟨s*(u-t),?_⟩⟩
  · linear_combination -t*e
  · linear_combination -u*e

/-- All coordinates share the same integer parameter. -/
theorem common_parameter {ι : Type*} (f : ι → ℤ[X]) (H : ℕ) (hH : H≠0)
    (localp : ∀ p e : ℕ, p.Prime → p^e∣H →
      ∃ t : ℤ, ∀ i, ((p:ℤ)^e)∣(f i).eval t) :
    ∃ t : ℤ, ∀ i, (H:ℤ)∣(f i).eval t := by
  induction H using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p e hp => simpa using localp p e hp dvd_rfl
  | coprime a b ha hb hab ia ib =>
    obtain ⟨t,ht⟩ := ia (by omega) (fun p e hp hd =>
      localp p e hp (hd.trans (dvd_mul_right a b)))
    obtain ⟨u,hu⟩ := ib (by omega) (fun p e hp hd =>
      localp p e hp (hd.trans (dvd_mul_left b a)))
    obtain ⟨v,hv,hw⟩ := combine hab t u
    refine ⟨v,fun i => ?_⟩
    have va := (eval_congr (f i) hv).dvd_iff.mpr (ht i)
    have vb := (eval_congr (f i) hw).dvd_iff.mpr (hu i)
    have cop : IsCoprime (a:ℤ) (b:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa)
    exact_mod_cast cop.mul_dvd va vb

/-- Two specializations of coprime clearing denominators on the same affine
polynomial family imply the existence of a single integral specialization. -/
theorem two_endpoints {ι : Type*} (f : ι → ℤ[X]) (H : ℕ) (hH : H≠0)
    {a b t u : ℤ} (cop : IsCoprime a b)
    (ht : ∀ i, (H:ℤ)∣a*(f i).eval t) (hu : ∀ i, (H:ℤ)∣b*(f i).eval u) :
    ∃ v : ℤ, ∀ i, (H:ℤ)∣(f i).eval v := by
  apply common_parameter f H hH
  intro p e hp hdiv
  have pi : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have div : (p:ℤ)^e∣(H:ℤ) := by exact_mod_cast hdiv
  by_cases c : (p:ℤ)∣a
  · have pb : ¬(p:ℤ)∣b := fun d => pi.not_isUnit (cop.isUnit_of_dvd' c d)
    have cb := pi.coprime_iff_not_dvd.mpr pb
    exact ⟨u,fun i => (show IsCoprime ((p:ℤ)^e) b from cb.pow_left).dvd_of_dvd_mul_left
      (div.trans (hu i))⟩
  · have ca := pi.coprime_iff_not_dvd.mpr c
    exact ⟨t,fun i => (show IsCoprime ((p:ℤ)^e) a from ca.pow_left).dvd_of_dvd_mul_left
      (div.trans (ht i))⟩

/-- The complete integer conclusion for any target admitting such a polynomial
family through two coprime-denominator specializations. -/
theorem three_cubes (f : Fin 3 → ℤ[X]) (H : ℕ) (hH : H≠0) (n : ℤ)
    (level : ∀ v : ℤ, ((f 0).eval v)^3+((f 1).eval v)^3+((f 2).eval v)^3=(H:ℤ)^3*n)
    {a b t u : ℤ} (cop : IsCoprime a b)
    (ht : ∀ i, (H:ℤ)∣a*(f i).eval t) (hu : ∀ i, (H:ℤ)∣b*(f i).eval u) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨v,hv⟩ := two_endpoints f H hH cop ht hu
  obtain ⟨x,hx⟩ := hv 0
  obtain ⟨y,hy⟩ := hv 1
  obtain ⟨z,hz⟩ := hv 2
  refine ⟨x,y,z,?_⟩
  have l := level v
  rw [hx,hy,hz] at l
  apply mul_left_cancel₀ (pow_ne_zero 3 (by exact_mod_cast hH : (H:ℤ)≠0))
  linear_combination l

/-- Values of an integer polynomial vector divided by H can interpolate two
integral endpoints at relatively prime moduli while staying integral everywhere. -/
theorem endpoint_patch {ι : Type*} (P : ι → ℤ[X]) (H A B : ℕ)
    (hH : H≠0) (hA : A≠0) (hB : B≠0) (cop : A.Coprime B)
    (x y : ι → ℤ) (e₀ : ∀ i, (P i).eval 0=(H:ℤ)*x i)
    (e₁ : ∀ i, (P i).eval 1=(H:ℤ)*y i) :
    ∃ t : ℤ, ∃ w : ι → ℤ, ∀ i, (P i).eval t=(H:ℤ)*w i ∧
      w i≡x i [ZMOD (A:ℤ)] ∧ w i≡y i [ZMOD (B:ℤ)] := by
  classical
  let F : Bool × ι → ℤ[X] := fun ⟨s,i⟩ => if s then
    C (A:ℤ)*(P i-C ((H:ℤ)*y i)) else C (B:ℤ)*(P i-C ((H:ℤ)*x i))
  have bez : IsCoprime (B:ℤ) A := Int.isCoprime_iff_nat_coprime.mpr (by simpa using cop.symm)
  have z : ∀ i, ((H*A*B:ℕ):ℤ)∣(B:ℤ)*(F i).eval 0 := by
    rintro ⟨s,i⟩; cases s
    · simp [F,e₀]
    · refine ⟨x i-y i,?_⟩; simp [F,e₀]; ring
  have o : ∀ i, ((H*A*B:ℕ):ℤ)∣(A:ℤ)*(F i).eval 1 := by
    rintro ⟨s,i⟩; cases s
    · refine ⟨y i-x i,?_⟩; simp [F,e₁]; ring
    · simp [F,e₁]
  obtain ⟨t,ht⟩ := two_endpoints F (H*A*B) (by positivity) bez z o
  have values (i : ι) : ∃ v : ℤ, (P i).eval t=(H:ℤ)*v ∧
      v≡x i [ZMOD (A:ℤ)] ∧ v≡y i [ZMOD (B:ℤ)] := by
    obtain ⟨u,hu⟩ := ht (false,i)
    obtain ⟨v,hv⟩ := ht (true,i)
    simp [F] at hu hv
    have ea : (P i).eval t-(H:ℤ)*x i=(H:ℤ)*A*u := by
      apply mul_left_cancel₀ (by exact_mod_cast hB : (B:ℤ)≠0)
      linear_combination hu
    have eb : (P i).eval t-(H:ℤ)*y i=(H:ℤ)*B*v := by
      apply mul_left_cancel₀ (by exact_mod_cast hA : (A:ℤ)≠0)
      linear_combination hv
    refine ⟨x i+A*u,by linear_combination ea,Int.modEq_iff_dvd.mpr ⟨-u,by ring⟩,?_⟩
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-v,?_⟩
    apply mul_left_cancel₀ (by exact_mod_cast hH : (H:ℤ)≠0)
    linear_combination ea-eb
  choose w hw using values
  exact ⟨t,w,hw⟩

#print axioms endpoint_patch

#print axioms common_parameter
#print axioms two_endpoints
#print axioms three_cubes
end ThreeCubesResearch.PolynomialDenominatorGluing
