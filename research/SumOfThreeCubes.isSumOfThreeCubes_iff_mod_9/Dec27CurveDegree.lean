import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! A degree bound for reciprocal pair sums on a fixed three-cubes surface. -/

namespace ThreeCubesResearch.RecipCurve
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L64-L70 (via LTS Wiki)
private theorem degrees_of_wronskian_zero {u v : Polynomial K} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u.derivative*v=u*v.derivative) : u.natDegree = v.natDegree := by
  have hc := congrArg leadingCoeff h
  simp only [leadingCoeff_mul, leadingCoeff_derivative] at hc
  apply Nat.cast_injective (R := K)
  apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hu) (leadingCoeff_ne_zero.mpr hv))
  linear_combination hc

variable {a D F J : Polynomial K}

noncomputable def bracket (a D : Polynomial K) : Polynomial K :=
  3 * a.derivative * D - 2 * a * D.derivative

omit [CharZero K] in
theorem bracket_eq (h : 4*a^3 + 3*D^2 = F) :
    3 * (bracket a D * D) = 3 * F * a.derivative - a * F.derivative := by
  have hd := congrArg derivative h
  norm_num [derivative_mul, derivative_pow, map_ofNat] at hd
  unfold bracket
  linear_combination 3 * a.derivative * h - a * hd

theorem bracket_ne (h : 4*a^3 + 3*D^2 = F)
    (hf : F ≠ 0) (hl : F.natDegree < 3*a.natDegree) : bracket a D ≠ 0 := by
  intro hb
  have ha : a ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hw := bracket_eq h
  rw [hb, zero_mul, mul_zero] at hw
  have he : (a^3).derivative * F = a^3 * F.derivative := by
    norm_num [derivative_pow, map_ofNat]
    linear_combination -a^2 * hw
  have hg := degrees_of_wronskian_zero (pow_ne_zero 3 ha) hf he
  rw [natDegree_pow] at hg
  omega

theorem mordell_degree (h : 4*a^3 + 3*D^2 = F)
    (hq : 0 < F.natDegree) (hl : F.natDegree < 3*a.natDegree) :
    2 * D.natDegree = 3 * a.natDegree ∧
    D.natDegree + 3 * (bracket a D).natDegree < 3 * F.natDegree := by
  have hf := ne_zero_of_natDegree_gt hq
  have ha : a ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have h4 : (4*a^3).natDegree = 3*a.natDegree := by
    rw [natDegree_mul (by norm_num) (pow_ne_zero 3 ha), natDegree_ofNat, natDegree_pow, zero_add]
  have hg := natDegree_sub_eq_right_of_natDegree_lt (p := F) (q := 4*a^3) (by omega)
  rw [show F - 4*a^3 = 3*D^2 by linear_combination -h, h4] at hg
  have hD : D ≠ 0 := by
    intro he
    simp [he] at hg
    omega
  rw [natDegree_mul (by norm_num) (pow_ne_zero 2 hD), natDegree_ofNat, natDegree_pow, zero_add] at hg
  refine ⟨hg, ?_⟩
  have hle := natDegree_sub_le (3 * F * a.derivative) (a * F.derivative)
  rw [← bracket_eq h, natDegree_mul (by norm_num) (mul_ne_zero (bracket_ne h hf hl) hD),
      natDegree_ofNat, natDegree_mul (bracket_ne h hf hl) hD] at hle
  have h1 : (3 * F * a.derivative).natDegree ≤ (3 * F).natDegree + a.derivative.natDegree :=
    natDegree_mul_le
  have h2 : (a * F.derivative).natDegree ≤ a.natDegree + F.derivative.natDegree := natDegree_mul_le
  rw [natDegree_mul (by norm_num) hf, natDegree_ofNat, natDegree_derivative] at h1
  rw [natDegree_derivative] at h2
  omega

theorem degree_bound {n : K} (hn : n ≠ 0)
    (h : 4*a^3 + 3*D^2 = C (4*n)*J^3 - 1)
    (hj : 0 < J.natDegree) (ha : J.natDegree < a.natDegree) :
    2 * D.natDegree = 3 * a.natDegree ∧
    D.natDegree + 3 * (bracket a D).natDegree < 9 * J.natDegree := by
  have hc : (C (4*n)*J^3).natDegree = 3*J.natDegree := by
    rw [natDegree_C_mul (mul_ne_zero (by norm_num) hn), natDegree_pow]
  have he := natDegree_sub_eq_left_of_natDegree_lt (p := C (4*n)*J^3) (q := 1) (by
    rw [hc, natDegree_one]; omega)
  have ht := mordell_degree h (by omega) (by omega)
  exact ⟨ht.1, by have := ht.2; omega⟩

variable {b c : Polynomial K} {n : K}

theorem cubic_divisor (h : a^3 + b^3 + c^3 = C n * J^3)
    (hp : b + c = 1) (hz : J ∣ c) (hm : J ∣ a + 1) : J^3 ∣ a+b := by
  obtain ⟨z,hz⟩ := hz
  obtain ⟨m,hm⟩ := hm
  have ha : a = J*m-1 := eq_sub_of_add_eq hm
  have hb : b = 1-J*z := by linear_combination hp - hz
  have ht : IsCoprime J (a^2-a*b+b^2) := by
    let u := C ((3:K)⁻¹)
    have hu : 3 * u = 1 := by
      unfold u
      rw [← show C (3:K) = 3 by rw [map_ofNat], ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
    refine ⟨u * (3*(m+z) - J*(m^2+m*z+z^2)), u, ?_⟩
    rw [ha, hb]
    linear_combination hu
  apply ht.pow_left.dvd_of_dvd_mul_right
  refine ⟨C n - z^3, ?_⟩
  rw [hz] at h
  linear_combination h

theorem projective_bound (hn : n ≠ 0) (hj : 0 < J.natDegree)
    (h : a^3 + b^3 + c^3 = C n * J^3) (hp : b + c = 1) :
    a.natDegree < 9*J.natDegree ∧ b.natDegree < 9*J.natDegree ∧
    c.natDegree < 9*J.natDegree ∧ (b-c).natDegree < 9*J.natDegree := by
  have he : 4*a^3 + 3*(b-c)^2 = C (4*n)*J^3 - 1 := by
    rw [map_mul, map_ofNat]
    linear_combination 4*h - ((b+c)^2 + (b+c) + 1 + 3*(b-c)^2)*hp
  have hbound : a.natDegree < 9*J.natDegree ∧ (b-c).natDegree < 9*J.natDegree := by
    by_cases hdeg : J.natDegree < a.natDegree
    · obtain ⟨heq,hlt⟩ := degree_bound hn he hj hdeg
      omega
    by_cases hz : b-c = 0
    · rw [hz, natDegree_zero]
      omega
    have hd := natDegree_sub_le (C (4*n)*J^3-1) (4*a^3)
    rw [show C (4*n)*J^3-1-4*a^3 = 3*(b-c)^2 by linear_combination -he,
      natDegree_mul (by norm_num) (pow_ne_zero 2 hz), natDegree_ofNat, natDegree_pow] at hd
    have h4 : (4*a^3).natDegree ≤ (4:Polynomial K).natDegree + (a^3).natDegree :=
      natDegree_mul_le
    rw [natDegree_ofNat,natDegree_pow] at h4
    have hc := natDegree_sub_le (C (4*n)*J^3) 1
    rw [natDegree_C_mul (mul_ne_zero (by norm_num) hn), natDegree_pow, natDegree_one] at hc
    omega
  have hb : (2*b).natDegree = b.natDegree := by
    simpa only [map_ofNat] using natDegree_C_mul (p := b) (show (2:K) ≠ 0 by norm_num)
  have hc : (2*c).natDegree = c.natDegree := by
    simpa only [map_ofNat] using natDegree_C_mul (p := c) (show (2:K) ≠ 0 by norm_num)
  have hu := natDegree_add_le 1 (b-c)
  have hv := natDegree_sub_le 1 (b-c)
  rw [show 1 + (b-c) = 2*b by linear_combination -hp, hb, natDegree_one] at hu
  rw [show 1 - (b-c) = 2*c by linear_combination -hp, hc, natDegree_one] at hv
  omega

end ThreeCubesResearch.RecipCurve
