import Dec26QuadChar
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! An odd collection of polynomial discriminants cannot have a square
product even over the rational function field. -/
namespace ThreeCubesResearch.QuadraticCharacter
open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
  {K : Type*} [Field K] [Algebra R[X] K] [IsFractionRing R[X] K]

def Row (t v : R[X]) : Prop := ∃ x d : R[X], 4*x^3+d^3+3*d*v=12*t

theorem sign (ρ : R →+* ZMod 3) (hρ : ∀ x, ρ x=0 → (3:R) ∣ x)
    {t : R[X]} (h₀ : ρ (t.coeff 0)=1) (h₁ : ρ (t.coeff 1)=1)
    (L : List R[X]) (hL : ∀ v ∈ L, Row t v) :
    atThree ρ L.prod = (-1)^L.length := by
  induction L with
  | nil => simp [atThree,trailingCoeff,natTrailingDegree_one,coeff_one]
  | cons v L ih =>
    obtain ⟨x,d,e⟩ := hL v (by simp)
    rw [List.prod_cons,atThree_mul,first ρ hρ h₀ h₁ e,
      ih (fun u h => hL u (List.mem_cons_of_mem _ h)),List.length_cons,pow_succ']

theorem odd_nonsquare [IsIntegrallyClosed R]
    (ρ : R →+* ZMod 3) (hρ : ∀ x, ρ x=0 → (3:R) ∣ x)
    {t : R[X]} (h₀ : ρ (t.coeff 0)=1) (h₁ : ρ (t.coeff 1)=1)
    (L : List R[X]) (hL : ∀ v ∈ L, Row t v) (ho : Odd L.length) :
    ¬ ∃ w : K, w^2=algebraMap R[X] K L.prod := by
  rintro ⟨w,hw⟩
  have hi : IsIntegral R[X] (w^2) := hw.symm ▸ isIntegral_algebraMap
  obtain ⟨p,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0<2) hi
  have e : p^2=L.prod := IsFractionRing.injective R[X] K (by rw [map_pow,hw])
  have h := sign ρ hρ h₀ h₁ L hL
  rw [ho.neg_one_pow,←e,pow_two,atThree_mul] at h
  exact (show ∀ a : ZMod 3, a*a ≠ -1 by decide) _ h

theorem integer_rows (L : List ℤ[X]) (hL : ∀ v ∈ L, Row (1+X) v) (ho : Odd L.length) :
    ¬ ∃ w : FractionRing ℤ[X], w^2=algebraMap ℤ[X] (FractionRing ℤ[X]) L.prod := by
  apply odd_nonsquare (Int.castRingHom (ZMod 3)) _ _ _ L hL ho
  · intro a e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp e
  · simp
  · simp [coeff_one]

#print axioms odd_nonsquare
#print axioms integer_rows
end ThreeCubesResearch.QuadraticCharacter
