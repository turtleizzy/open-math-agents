import Mathlib

/-!
An obstruction in the first integral disc of a hypothetical
linear-target section. The shifted valuation argument is separate.
-/

namespace ThreeCubesResearch.GRArtin
open Polynomial

variable {K : Type*} [Field K] {A P R H Q : K[X]} {c d : K}

lemma no_remainder (hc : c ≠ 0) (h : R.natDegree < A.natDegree)
    (e : R^3=A^2*(R+C c+A*Q)) : False := by
  have a : A≠0 := by intro t;rw [t,natDegree_zero] at h;omega
  have da : (A^2).natDegree=2*A.natDegree := natDegree_pow ..
  have dr : (R^3).natDegree=3*R.natDegree := natDegree_pow ..
  have b₀ := natDegree_add_le R (C c)
  rw [natDegree_C] at b₀
  have b : (R+C c+A*Q).natDegree<A.natDegree := by
    by_cases hb : R+C c+A*Q=0
    · rw [hb,natDegree_zero];omega
    have t := congrArg natDegree e
    rw [natDegree_mul (pow_ne_zero 2 a) hb] at t
    omega
  have q : Q=0 := by
    by_contra hq
    have t := natDegree_sub_le (R+C c+A*Q) (R+C c)
    rw [add_sub_cancel_left,natDegree_mul a hq] at t
    omega
  rw [q,mul_zero,add_zero] at e
  have hb : R+C c≠0 := by
    intro hb
    rw [hb,mul_zero] at e
    have hR : R=0 := eq_zero_of_pow_eq_zero e
    rw [hR,zero_add] at hb
    exact hc (C_eq_zero.mp hb)
  have t := congrArg natDegree e
  rw [natDegree_mul (pow_ne_zero 2 a) hb] at t
  have t' := natDegree_sub_le (R+C c) (C c)
  rw [add_sub_cancel_right,natDegree_C] at t'
  omega

variable [CharP K 3]

theorem obstruction (ha : 0<A.natDegree) (hc : c ≠ 0)
    (e : A^2*P=(P-C c-H)^3) : ¬ A∣H := by
  rintro ⟨L,rfl⟩
  let B := P-C c-A*L
  let Q := B/A
  let R := B%A
  have div : R+A*Q=B := EuclideanDomain.mod_add_div B A
  have d : R.natDegree<A.natDegree := natDegree_mod_lt B ha.ne'
  have e' : (R+A*Q)^3=A^2*P := by rw [div]; exact e.symm
  rw [add_pow_char _ _ 3] at e'
  apply no_remainder (Q:=Q+L-Q^3) hc d
  unfold B at div
  linear_combination e'-A^2*div

theorem differential (ha : 0<A.natDegree) (hc : c ≠ 0) (hd : d ≠ 0)
    (hp : IsCoprime A P) (e : A^2*P=(P-C c-H)^3)
    (hh : X*derivative H=C d*H) : ¬ A∣P^2*derivative H := by
  intro h
  have h₀ := (hp.pow_right (n:=2)).dvd_of_dvd_mul_left h
  have h₁ : A∣C d*H := by rw [← hh];exact dvd_mul_of_dvd_right h₀ _
  have h₂ : A∣C d⁻¹*(C d*H) := dvd_mul_of_dvd_right h₁ _
  rw [←mul_assoc,←map_mul,inv_mul_cancel₀ hd,map_one,one_mul] at h₂
  exact obstruction ha hc e h₂

#print axioms no_remainder
#print axioms obstruction
#print axioms differential

end ThreeCubesResearch.GRArtin
