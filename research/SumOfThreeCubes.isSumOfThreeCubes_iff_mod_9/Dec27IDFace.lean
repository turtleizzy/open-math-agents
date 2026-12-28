import Mathlib

/-! Characteristic-three equations with a square and a twisted cubic. -/

namespace ThreeCubesResearch.IDFace

open Polynomial

variable {k : Type*} [Field k] [CharP k 3]
variable {A B : k[X]} {a b c d e : k}

omit [CharP k 3] in
lemma degree_lt (hb : b ≠ 0) (ha : A.natDegree ≠ 0)
    (eq : C a*A^2 = C b*B^3 + C c*B + C d*X + C e) : B.natDegree < A.natDegree := by
  have eq' : C b*B^3 = C a*A^2 - C c*B - C d*X - C e := by linear_combination -eq
  have h := congrArg natDegree eq'
  rw [natDegree_C_mul hb, natDegree_pow] at h
  have h1 := natDegree_sub_le (C a*A^2 - C c*B - C d*X) (C e)
  have h2 := natDegree_sub_le (C a*A^2 - C c*B) (C d*X)
  have h3 := natDegree_sub_le (C a*A^2) (C c*B)
  have h4 := natDegree_C_mul_le a (A^2)
  have h5 := natDegree_C_mul_le c B
  have h6 := natDegree_C_mul_le d X
  rw [natDegree_C] at h1
  rw [natDegree_pow] at h4
  rw [natDegree_X] at h6
  omega

lemma first (ha : a ≠ 0) (hb : b ≠ 0) (ha' : A.natDegree ≠ 0)
    (eq : C a*A^2 = C b*B^3 + C c*B + C d*X + C e) :
    derivative A = 0 ∧ C c * derivative B + C d = 0 := by
  have h2 : ((2 : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k 3 2]
    decide
  have h := congrArg (fun f => derivative f) eq
  simp only [derivative_C_mul, derivative_pow, map_add, derivative_C, derivative_X,
    CharP.cast_eq_zero k 3, C_0, zero_mul, mul_zero, zero_add, mul_one, add_zero,
    show 2 - 1 = 1 by decide, pow_one] at h
  have hz : derivative A = 0 := by
    by_contra hn
    have hd : A ∣ C c * derivative B + C d := by
      rw [← h]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have hA : A ≠ 0 := by rintro rfl; simp at ha'
    have hnz : C c * derivative B + C d ≠ 0 := by
      rw [← h]
      exact mul_ne_zero (C_ne_zero.mpr ha)
        (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr h2) hA) hn)
    have h1 := natDegree_le_of_dvd hd hnz
    have h3 := natDegree_add_le (C c * derivative B) (C d)
    rw [natDegree_C] at h3
    have h4 := natDegree_C_mul_le c (derivative B)
    have h5 := natDegree_derivative_le B
    have h6 := degree_lt hb ha' eq
    omega
  exact ⟨hz, by simpa [hz] using h.symm⟩

theorem step (ha : a ≠ 0) (hb : b ≠ 0) (hr : c ≠ 0 ∨ d ≠ 0)
    (eq : C a*A^2 = C b*B^3 + C c*B + C d*X + C e) (hn : A.natDegree ≠ 0) :
    ∃ (P Q : k[X]) (d' : k), P.natDegree < A.natDegree ∧ P.natDegree ≠ 0 ∧
      (c ≠ 0 ∨ d' ≠ 0) ∧ C a*P^2 = C b*Q^3 + C c*Q + C d'*X + C e := by
  obtain ⟨hA,hB⟩ := first ha hb hn eq
  have hc : c ≠ 0 := by
    intro h
    exact (C_ne_zero.mpr (hr.resolve_left (not_not.mpr h))) (by simpa [h] using hB)
  let r := d / c
  have hr' : c*r = d := by dsimp [r]; field_simp
  have hs : C c * C r = C d := by rw [← map_mul, hr']
  let D := B + C r * X
  have hD : derivative D = 0 := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hc)
    dsimp [D]
    rw [map_add, derivative_C_mul, derivative_X, mul_one, mul_add, hs, mul_zero]
    exact hB
  have hd := expand_contract 3 hD (by decide)
  have ht := expand_contract 3 hA (by decide)
  have hdeg := congrArg natDegree ht
  rw [natDegree_expand] at hdeg
  have hlt : (contract 3 A).natDegree < A.natDegree := by omega
  have hne : (contract 3 A).natDegree ≠ 0 := by omega
  have eq' : C a*(contract 3 A)^2 = C b*(contract 3 D)^3 + C c*(contract 3 D) +
      C (-(b*r^3))*X + C e := by
    apply expand_injective (R := k) (n := 3) (by decide)
    simp only [map_add, map_mul, map_pow, expand_C, expand_X, hd, ht, map_neg]
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    dsimp [D]
    rw [add_pow_char B (C r * X) 3]
    linear_combination eq - X * hs
  exact ⟨_,_,_,hlt,hne,Or.inl hc,eq'⟩

theorem constant (ha : a ≠ 0) (hb : b ≠ 0) (hr : c ≠ 0 ∨ d ≠ 0)
    (eq : C a*A^2 = C b*B^3 + C c*B + C d*X + C e) : A.natDegree = 0 := by
  generalize hk : A.natDegree = n
  induction n using Nat.strong_induction_on generalizing A B d with
  | h n ih =>
    by_contra h
    obtain ⟨P,Q,g,hlt,hne,hg,hP⟩ := step ha hb hr eq (hk ▸ h)
    exact hne (ih _ (hlt.trans_eq hk) hg hP rfl)

#print axioms constant

end ThreeCubesResearch.IDFace
