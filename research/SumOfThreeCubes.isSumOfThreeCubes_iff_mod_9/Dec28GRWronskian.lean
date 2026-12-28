import Mathlib

/-!
A degree obstruction for the Wronskian of two polynomials.
Three derivatives vanish in characteristic three, giving a relation on the minors.
-/

namespace ThreeCubesResearch.GRWronskian

open Polynomial

variable {K : Type*} [Field K] {M P H Y : K[X]} {a b c : K}

local notation "δ" => derivative

section Three

variable [CharP K 3]

lemma third (T : K[X]) : δ (δ (δ T)) = 0 := by
  ext n
  rw [coeff_derivative, coeff_derivative, coeff_derivative, coeff_zero]
  simp only [← Nat.cast_succ]
  have h : 3 ∣ n + 1 ∨ 3 ∣ n + 1 + 1 ∨ 3 ∣ n + 1 + 1 + 1 := by omega
  rcases h with h | h | h
  · rw [(CharP.cast_eq_zero_iff K 3 _).mpr h, mul_zero]
  · rw [(CharP.cast_eq_zero_iff K 3 _).mpr h, mul_zero, zero_mul]
  · rw [(CharP.cast_eq_zero_iff K 3 _).mpr h, mul_zero, zero_mul, zero_mul]

lemma minors (h : H = P * δ M - M * δ P) :
    P * δ (δ H) = δ P * δ H - δ (δ P) * H := by
  rw [h]
  simp only [map_sub, map_add, derivative_mul, third]
  ring

lemma identities (h : H = P * δ M - M * δ P)
    (e : M * H = (C a * P + C b) * δ P + C c)
    (f : Y = δ M * H - C a * (δ P)^2) :
    P * Y = H^2 + C b * (δ P)^2 + C c * δ P ∧
    P * M * δ (δ H) = -(C c * δ (δ P) + Y * δ P) := by
  have e' := congrArg (fun T => δ T) e
  simp only [derivative_mul, map_add, derivative_C, zero_mul, zero_add, add_zero] at e'
  constructor
  · linear_combination P * f - H * h + δ P * e
  · linear_combination M * minors h + δ P * (e' + f) - δ (δ P) * e

end Three

lemma degree_H (ha : a ≠ 0) (hp : P ≠ 0) (d : P.natDegree < M.natDegree)
    (hu : δ P ≠ 0) (e : M * H = (C a * P + C b) * δ P + C c) :
    H ≠ 0 ∧ H.natDegree < (δ P).natDegree := by
  have hm : M ≠ 0 := by rintro rfl; simp at d
  have hd : P.natDegree ≠ 0 := fun h => hu (derivative_of_natDegree_zero h)
  have hr : C a * (P * δ P) = M * H - C b * δ P - C c := by linear_combination -e
  have h1 := congrArg natDegree hr
  rw [natDegree_C_mul ha, natDegree_mul hp hu] at h1
  have h2 := natDegree_sub_le (M * H - C b * δ P) (C c)
  have h3 := natDegree_sub_le (M * H) (C b * δ P)
  have h4 := natDegree_C_mul_le b (δ P)
  rw [natDegree_C] at h2
  have hn : H ≠ 0 := by
    intro h
    rw [h, mul_zero, natDegree_zero] at h3
    rw [h, mul_zero] at h1 h2
    omega
  have d1 := congrArg natDegree e
  rw [natDegree_mul hm hn] at d1
  have d2 := natDegree_add_le ((C a * P + C b) * δ P) (C c)
  rw [natDegree_C] at d2
  have d3 := natDegree_mul_le (p := C a * P + C b) (q := δ P)
  have d4 := natDegree_add_le (C a * P) (C b)
  rw [natDegree_C_mul ha, natDegree_C] at d4
  exact ⟨hn, by omega⟩

lemma vanish_Y (hm : M ≠ 0) (hp : P ≠ 0) (d : P.natDegree < M.natDegree)
    (hu : δ P ≠ 0) (dh : H.natDegree < (δ P).natDegree)
    (u : P * Y = H^2 + C b * (δ P)^2 + C c * δ P)
    (v : P * M * δ (δ H) = -(C c * δ (δ P) + Y * δ P)) :
    Y = 0 := by
  by_contra hy
  have du := natDegree_derivative_lt
    (show P.natDegree ≠ 0 from fun h => hu (derivative_of_natDegree_zero h))
  have ddu := natDegree_derivative_lt (show (δ P).natDegree ≠ 0 by omega)
  have dy : Y.natDegree < P.natDegree := by
    have d1 := congrArg natDegree u
    rw [natDegree_mul hp hy] at d1
    have d2 := natDegree_add_le (H^2 + C b * (δ P)^2) (C c * δ P)
    have d3 := natDegree_add_le (H^2) (C b * (δ P)^2)
    have d4 := natDegree_C_mul_le b ((δ P)^2)
    have d5 := natDegree_C_mul_le c (δ P)
    rw [natDegree_pow] at d3 d4
    omega
  have dz : δ (δ H) = 0 := by
    by_contra hz
    have d1 := congrArg natDegree v
    rw [natDegree_mul (mul_ne_zero hp hm) hz, natDegree_mul hp hm, natDegree_neg] at d1
    have d2 := natDegree_add_le (C c * δ (δ P)) (Y * δ P)
    rw [natDegree_mul hy hu] at d2
    have d3 := natDegree_C_mul_le c (δ (δ P))
    omega
  have e : Y * δ P = -(C c * δ (δ P)) := by
    rw [dz, mul_zero] at v
    linear_combination v
  have d1 := congrArg natDegree e
  rw [natDegree_mul hy hu, natDegree_neg] at d1
  have d2 := natDegree_C_mul_le c (δ (δ P))
  omega


lemma last (ha : a ≠ 0) (hp : P ≠ 0) (d : P.natDegree < M.natDegree)
    (hu : δ P ≠ 0) (e : M * H = (C a * P + C b) * δ P + C c)
    (eq : H^2 + C b * (δ P)^2 + C c * δ P = 0) : False := by
  obtain ⟨hh, dh⟩ := degree_H ha hp d hu e
  have hb : b = 0 := by
    by_contra hn
    have h : C b * (δ P)^2 = -(H^2 + C c * δ P) := by linear_combination eq
    have d1 := congrArg natDegree h
    rw [natDegree_C_mul hn, natDegree_pow, natDegree_neg] at d1
    have d2 := natDegree_add_le (H^2) (C c * δ P)
    rw [natDegree_pow] at d2
    have d3 := natDegree_C_mul_le c (δ P)
    omega
  rw [hb, C_0, zero_mul, add_zero] at eq
  rw [hb, C_0, add_zero] at e
  have hc : c ≠ 0 := by
    intro h
    rw [h, C_0, zero_mul, add_zero] at eq
    exact pow_ne_zero 2 hh eq
  have hunit : H ∣ (C c)^2 := by
    refine ⟨C a * P * H + C c * M, ?_⟩
    linear_combination -C a * P * eq - C c * e
  have dh0 := natDegree_le_of_dvd hunit (pow_ne_zero 2 (C_ne_zero.mpr hc))
  have d1 := congrArg natDegree (show C c * δ P = -(H^2) by linear_combination eq)
  rw [natDegree_C_mul hc, natDegree_neg, natDegree_pow] at d1
  rw [natDegree_pow, natDegree_C] at dh0
  omega

variable [CharP K 3]

theorem zero_derivatives (ha : a ≠ 0) (hp : P ≠ 0) (d : P.natDegree < M.natDegree)
    (h : H = P * δ M - M * δ P)
    (e : M * H = (C a * P + C b) * δ P + C c) :
    δ M = 0 ∧ δ P = 0 ∧ c = 0 := by
  have hm : M ≠ 0 := by rintro rfl; simp at d
  have hu : δ P = 0 := by
    by_contra hn
    let Y := δ M * H - C a * (δ P)^2
    obtain ⟨u, v⟩ := identities (Y := Y) h e rfl
    have hy := vanish_Y hm hp d hn (degree_H ha hp d hn e).2 u v
    rw [hy, mul_zero] at u
    exact last ha hp d hn e u.symm
  rw [hu, mul_zero, zero_add] at e
  have hh : H = 0 := by
    by_contra hn
    have d1 := congrArg natDegree e
    rw [natDegree_mul hm hn, natDegree_C] at d1
    omega
  rw [hh, mul_zero] at e
  rw [hh, hu, mul_zero, sub_zero] at h
  exact ⟨(mul_eq_zero.mp h.symm).resolve_left hp, hu, C_eq_zero.mp e.symm⟩

lemma square (T : K[X]) : δ (T^2) = -(T * δ T) := by
  have h : (3 : K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 3
  rw [derivative_pow]
  norm_num [C_ofNat]
  linear_combination T * δ T * h

theorem face {R : K[X]} {e t : K}
    (ha : a ≠ 0) (hp : P ≠ 0) (d : P.natDegree < M.natDegree)
    (eq : M^2 * P - C a * P^2 + C b * P + C c * X + C e = C t * R^3) :
    δ M = 0 ∧ δ P = 0 ∧ c = 0 := by
  have hR : δ (R^3) = 0 := by rw [derivative_pow, CharP.cast_eq_zero K 3]; simp
  have h := congrArg (fun T => δ T) eq
  simp only [map_add, map_sub, derivative_C, derivative_X, mul_one, add_zero,
    derivative_mul, hR, square] at h
  apply zero_derivatives (b := b) ha hp d rfl
  linear_combination -h

theorem degree {R : K[X]} {e t : K}
    (ha : a ≠ 0) (hp : P ≠ 0) (hc : c ≠ 0)
    (eq : M^2 * P - C a * P^2 + C b * P + C c * X + C e = C t * R^3) :
    M.natDegree ≤ P.natDegree := by
  by_contra! h
  exact hc (face ha hp h eq).2.2

#print axioms face
#print axioms degree
#print axioms third
#print axioms minors
#print axioms identities
#print axioms degree_H
#print axioms vanish_Y
#print axioms last
#print axioms zero_derivatives

end ThreeCubesResearch.GRWronskian
