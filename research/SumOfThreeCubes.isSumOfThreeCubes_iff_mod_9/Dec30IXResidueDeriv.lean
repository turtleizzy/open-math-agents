import Mathlib

/-! The characteristic-p obstruction for a rational truncated logarithm. -/
namespace ThreeCubesResearch.IX.Residue

open Polynomial

variable {F : Type*} [Field F]

/-- Every nonzero root of f is a root of w, with no condition at 0. -/
theorem clears_logDerivative {f w : F[X]} {d : ℕ} (hd : f ∣ X ^ d * w ^ 2) :
    f ∣ X * w * derivative f := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ a ha => exact ha.dvd
  | h₃ a b _ hb ih =>
    have h1 : b ∣ X * w := by
      rcases hb.dvd_or_dvd ((dvd_mul_right b a).trans hd) with h|h
      · exact dvd_mul_of_dvd_left (hb.dvd_of_dvd_pow h) w
      · exact dvd_mul_of_dvd_right (hb.dvd_of_dvd_pow h) X
    have h2 := ih ((dvd_mul_left a b).trans hd)
    rw [derivative_mul]
    convert dvd_add
      (mul_dvd_mul (dvd_mul_of_dvd_left h1 (derivative b)) (dvd_refl a))
      (mul_dvd_mul (dvd_refl b) h2) using 1
    ring

theorem clears_order {f q r : F[X]} (hf : f ≠ 0) {n : ℕ}
    (hr : (X - 1)^n ∣ r) (he : f * q = X * r * derivative f) :
    (X - 1)^(n-1) ∣ q := by
  by_cases hq : q = 0
  · simp [hq]
  have h : f * q ≠ 0 := mul_ne_zero hf hq
  have aux : (X - C (1 : F)) ^ (n + (f.rootMultiplicity 1 - 1)) ∣ f * q := by
    rw [he, pow_add]
    apply mul_dvd_mul
    · rw [map_one]
      exact dvd_mul_of_dvd_right hr X
    · exact pow_sub_one_dvd_derivative_of_pow_dvd (f.pow_rootMultiplicity_dvd 1)
  have hb := (le_rootMultiplicity_iff h).mpr aux
  rw [rootMultiplicity_mul h] at hb
  rw [← map_one (C : F →+* F[X]), ← le_rootMultiplicity_iff hq]
  omega

theorem natDegree_X_deriv_le (f : F[X]) :
    (X * derivative f).natDegree ≤ f.natDegree := by
  by_cases hz : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hz]
    simp
  have := natDegree_derivative_lt hz
  apply natDegree_mul_le.trans
  rw [natDegree_X]
  omega

theorem natDegree_logDeriv_le {f w t : F[X]} (hf : f ≠ 0)
    (he : X * w * derivative f = f * t) : t.natDegree ≤ w.natDegree := by
  by_cases ht : t = 0
  · simp [ht]
  have h : (f * t).natDegree ≤ w.natDegree + f.natDegree := by
    rw [← he, mul_comm X, mul_assoc]
    exact natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_X_deriv_le f) _)
  rw [natDegree_mul hf ht] at h
  omega

theorem truncated_obstruction {f w l t : F[X]} {n : ℕ} (hf : f ≠ 0)
    (he : X * w * derivative f = f * t)
    (hr : (X - 1)^n ∣ w + l * f)
    (hl : (X - 1)^(n-1) ∣ 1 - X * derivative l) :
    (X - 1)^(n-1) ∣ f + X * derivative w - t := by
  have hd := dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hr) X
  have hd' := clears_order (q := t + X * l * derivative f) hf hr (by
    rw [mul_add, ← he]
    ring)
  convert dvd_sub (dvd_add (dvd_mul_of_dvd_right hl f) hd) hd' using 1
  rw [map_add, derivative_mul]
  ring

variable {p : ℕ} [CharP F p]

theorem coeff_X_deriv_multiple (u : F[X]) (j : ℕ) :
    (X * derivative u).coeff (p*j) = 0 := by
  rcases Nat.eq_zero_or_eq_succ_pred (p*j) with h|h
  · rw [h, coeff_X_mul_zero]
  rw [h, coeff_X_mul, coeff_derivative, ← Nat.cast_succ, ← h, Nat.cast_mul,
    CharP.cast_eq_zero, zero_mul, mul_zero]

theorem residue_nonzero {f w t : F[X]} (hp : 2 ≤ p) (hf : f ≠ 0)
    (he : X * w * derivative f = f * t) : f + X * derivative w - t ≠ 0 := by
  have hn : C ((p-1 : ℕ) : F) = -1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, CharP.cast_eq_zero, zero_sub, map_neg, map_one]
  have hu : f ^ p + X * derivative (w * f ^ (p - 1)) =
      f ^ (p - 1) * (f + X * derivative w - t) := by
    rw [derivative_mul, derivative_pow, hn]
    have hp1 : f ^ p = f ^ (p-1) * f := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hp2 : f ^ (p-1) = f ^ (p-1-1) * f := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hp1, hp2]
    linear_combination -(f ^ (p-1-1)) * he
  intro h
  rw [h, mul_zero] at hu
  have aux := congrArg (fun a : F[X] => a.coeff (p * f.natDegree)) hu
  simp only [coeff_add, coeff_pow_mul_natDegree, coeff_X_deriv_multiple (p:=p), add_zero,
    coeff_zero] at aux
  exact pow_ne_zero p (leadingCoeff_ne_zero.mpr hf) aux

/-- A degree strictly below p−1 cannot support a rational logarithm through
order p when all nonzero denominator roots occur in the numerator. -/
theorem no_truncated_log {p : ℕ} [CharP F p] (hp : 2 ≤ p)
    {f w l : F[X]} {d : ℕ} (hf : f ≠ 0)
    (hfw : f ∣ X ^ d * w ^ 2)
    (hr : (X - 1)^p ∣ w + l * f)
    (hl : (X - 1)^(p-1) ∣ 1 - X * derivative l)
    (df : f.natDegree < p-1) (dw : w.natDegree < p-1) : False := by
  obtain ⟨t,ht⟩ := clears_logDerivative hfw
  have he := truncated_obstruction hf ht hr hl
  have le := natDegree_le_of_dvd he (residue_nonzero hp hf ht)
  have hb : (f + X * derivative w - t).natDegree < p - 1 :=
    lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt
      (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt df (lt_of_le_of_lt (natDegree_X_deriv_le w) dw)))
      (lt_of_le_of_lt (natDegree_logDeriv_le hf ht) dw))
  have h1 : (X - (1 : F[X])).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : F)
  rw [natDegree_pow, h1, mul_one] at le
  exact (lt_irrefl _) (lt_of_le_of_lt le hb)

#print axioms no_truncated_log

end ThreeCubesResearch.IX.Residue
