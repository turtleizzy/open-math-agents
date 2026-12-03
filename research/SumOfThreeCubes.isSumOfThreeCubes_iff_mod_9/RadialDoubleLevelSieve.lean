import Mathlib

/-! Elementary obstructions to an integral radial double and the four
congruences in the progression of represented prime levels. -/
namespace ThreeCubesResearch.RadialDoubleLevelSieve

theorem double_factor {R : Type*} [CommRing R] (a b : R) :
    4*b*(2*a+b)^3-3*(a^2+4*a*b+b^2)^2=(b+3*a)*(b-a)^3 := by ring

theorem two_equations {R : Type*} [CommRing R] {a b m S W z : R}
    (prod : (2*a+b)^3*S*W^2=m*(a^2+4*a*b+b^2)^2)
    (level : S^3+4*z^3+3*S*W^2=4*b*m) :
    (2*a+b)^3*(S^3+4*z^3)=m*(b+3*a)*(b-a)^3 := by
  linear_combination (2*a+b)^3*level - 3*prod + m*double_factor a b

theorem no_binary_zero {k : Type*} [Field k] {S z : k}
    (two : (2:k) ≠ 0) (noncube : ∀ u : k, u^3 ≠ 2)
    (h : S^3+4*z^3=0) : S=0 ∧ z=0 := by
  by_cases hz : z=0
  · have hs : S^3=0 := by simpa [hz] using h
    exact ⟨(pow_eq_zero_iff (by decide)).mp hs,hz⟩
  have hs : S≠0 := by
    intro hS
    rw [hS] at h
    have hh : (2:k)^2*z^3=0 := by linear_combination h
    exact (mul_ne_zero (pow_ne_zero 2 two) (pow_ne_zero 3 hz)) hh
  exfalso
  apply noncube (-2*z/S)
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 3 hs)).2
  linear_combination -2*h

theorem forbidden_factor {k : Type*} [Field k] {a b m S W z : k}
    (two : (2:k)≠0) (three : (3:k)≠0) (noncube : ∀ u : k, u^3≠2)
    (unit : m ≠ 0) (bunit : b ≠ 0)
    (prod : (2*a+b)^3*S*W^2=m*(a^2+4*a*b+b^2)^2)
    (level : S^3+4*z^3+3*S*W^2=4*b*m) : b-a≠0 := by
  intro same
  have ha : a=b := (sub_eq_zero.mp same).symm
  subst a
  have second := two_equations prod level
  have unitS : (2*b+b)^3≠0 := pow_ne_zero 3 (by
    rw [show 2*b+b=3*b by ring]; exact mul_ne_zero three bunit)
  have zero : S^3+4*z^3=0 :=
    (mul_eq_zero.mp (by simpa using second)).resolve_left unitS
  have hS := (no_binary_zero two noncube zero).1
  have fu : b^2+4*b*b+b^2≠0 := by
    rw [show b^2+4*b*b+b^2=2*3*b^2 by ring]
    exact mul_ne_zero (mul_ne_zero two three) (pow_ne_zero 2 bunit)
  exact (mul_ne_zero unit (pow_ne_zero 2 fu)) (by simpa [hS] using prod.symm)

theorem cofactor_valuations {vS vW vf vD vB vz : ℕ}
    (prod : vS+2*vW=1+2*vf) (cubic : vS>0 → vD=0 → vB=0 → 3*vz=1) :
    0<vD ∨ 0<vB := by omega

theorem four_fixed_primes :
    (∀ u : ZMod 7, u^3 ≠ 2) ∧ (∀ u : ZMod 13, u^3 ≠ 2) ∧
    (∀ u : ZMod 19, u^3 ≠ 2) ∧ (∀ u : ZMod 37, u^3 ≠ 2) := by decide

theorem four_residues (p : ℤ) (hp : 63973 ∣ p-3072) :
    7 ∣ 3*p+3 ∧ 13 ∣ 3*p+1 ∧ 19 ∣ 3*p-1 ∧ 37 ∣ 3*p-3 := by
  obtain ⟨k,hk⟩ := hp
  exact ⟨⟨27417*k+1317,by omega⟩,⟨14763*k+709,by omega⟩,
    ⟨10101*k+485,by omega⟩,⟨5187*k+249,by omega⟩⟩

theorem represented_prime_example :
    Nat.Prime 12605753 ∧ (12605753:ℤ)%63973=3072 ∧
    (-221:ℤ)^3+225^3+229^3=12605753 := by
  norm_num

#print axioms two_equations
#print axioms forbidden_factor
#print axioms cofactor_valuations
#print axioms four_residues
#print axioms represented_prime_example
end ThreeCubesResearch.RadialDoubleLevelSieve
