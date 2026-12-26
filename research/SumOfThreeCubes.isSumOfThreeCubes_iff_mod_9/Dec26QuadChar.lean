import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! At a target 3t with t(0) = t'(0) = 1 modulo three, each
coefficientwise integral quadratic test has the same nonsquare
initial coefficient. This rules out odd square products. -/
namespace ThreeCubesResearch.QuadraticCharacter
open Polynomial

variable {R : Type*} [CommRing R]
noncomputable def atThree (ρ : R →+* ZMod 3) (v : R[X]) : ZMod 3 :=
  trailingCoeff (v.map ρ)

theorem atThree_mul (ρ : R →+* ZMod 3) (u v : R[X]) :
    atThree ρ (u*v)=atThree ρ u * atThree ρ v := by
  simp [atThree,trailingCoeff_mul]

theorem low {p : (ZMod 3)[X]} (h : p.coeff 0 = -1 ∨
    p.coeff 0 = 0 ∧ p.coeff 1 = -1) :
    p.trailingCoeff = -1 := by
  show p.coeff p.natTrailingDegree = -1
  rcases h with e | ⟨e,f⟩
  · rw [natTrailingDegree_eq_zero.mpr (.inr (by rw [e]; decide)),e]
  · have hf : p.coeff 1 ≠ 0 := by rw [f]; decide
    have hp : p ≠ 0 := fun h => hf (by simp [h])
    have h₀ : p.natTrailingDegree ≠ 0 := fun h =>
      (natTrailingDegree_eq_zero.mp h).elim hp (fun u => u e)
    have h₁ := natTrailingDegree_le_of_ne_zero hf
    rw [show p.natTrailingDegree = 1 by omega,f]

theorem table : ∀ d d' v v' : ZMod 3,
    -d^3+d*v=1 → d'*v+d*v'=1 → v= -1 ∨ (v=0 ∧ v'= -1) := by decide

variable [IsDomain R] [CharZero R]

theorem first (ρ : R →+* ZMod 3) (hρ : ∀ x, ρ x=0 → (3:R) ∣ x)
    {x d v t : R[X]} (h₀ : ρ (t.coeff 0)=1) (h₁ : ρ (t.coeff 1)=1)
    (eq : 4*x^3+d^3+3*d*v=12*t) : atThree ρ v= -1 := by
  have h3 : (3 : (ZMod 3)[X])=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 3 →+* (ZMod 3)[X]) (show (3:ZMod 3)=0 by decide)
  have h4 : (4 : (ZMod 3)[X])=1 := by linear_combination h3
  have h12 : (12 : (ZMod 3)[X])=0 := by linear_combination 4*h3
  have hxd : (x+d).map ρ=0 := by
    have em := congrArg (mapRingHom ρ) eq
    simp only [map_add,map_mul,map_pow,map_ofNat,h3,h4,h12,zero_mul,add_zero,one_mul] at em
    rw [coe_mapRingHom] at em
    rw [Polynomial.map_add]
    have hc : (x.map ρ+d.map ρ)^3=0 := by
      linear_combination em + (x.map ρ*d.map ρ*(x.map ρ+d.map ρ))*h3
    exact (eq_zero_of_pow_eq_zero hc)
  have ex (i : ℕ) : ρ (x.coeff i) = -ρ (d.coeff i) := by
    apply eq_neg_of_add_eq_zero_left
    simpa using congrArg (fun p : (ZMod 3)[X] => p.coeff i) hxd
  obtain ⟨c,hc⟩ := hρ (x.coeff 0 + d.coeff 0) (by rw [map_add,ex]; ring)
  have at0 (P : R[X]) : constantCoeff P=P.coeff 0 := rfl
  have e₀ := congrArg constantCoeff eq
  have e₁ := congrArg constantCoeff (congrArg derivative eq)
  simp only [map_add,map_mul,map_pow,map_ofNat] at e₀
  simp only [at0] at e₀
  have ed : -(d.coeff 0)^3 + d.coeff 0*v.coeff 0 +
      12*c*((d.coeff 0)^2-3*c*d.coeff 0+3*c^2)=4*t.coeff 0 := by
    apply mul_left_cancel₀ (show (3:R) ≠ 0 by norm_num)
    linear_combination e₀ - 4*((x.coeff 0)^2+x.coeff 0*(3*c-d.coeff 0)+
      (3*c-d.coeff 0)^2)*hc
  have ek : 4*(x.coeff 0)^2*x.coeff 1 + (d.coeff 0)^2*d.coeff 1 +
      d.coeff 1*v.coeff 0+d.coeff 0*v.coeff 1=4*t.coeff 1 := by
    apply mul_left_cancel₀ (show (3:R) ≠ 0 by norm_num)
    simp only [map_add,derivative_mul,derivative_pow,derivative_ofNat,zero_mul,zero_add,
      map_mul,map_pow,map_ofNat] at e₁
    simp [at0,coeff_derivative] at e₁
    linear_combination e₁
  have hfour : (4:ZMod 3)=1 := by decide
  have htwelve : (12:ZMod 3)=0 := by decide
  have ed' := congrArg ρ ed
  have ek' := congrArg ρ ek
  simp only [map_add,map_neg,map_mul,map_pow,map_ofNat,ex,h₀,h₁,hfour,htwelve,
    one_mul,zero_mul,add_zero] at ed' ek'
  apply low
  rw [coeff_map,coeff_map]
  apply table _ (ρ (d.coeff 1)) _ _ ed'
  linear_combination ek'

end ThreeCubesResearch.QuadraticCharacter
