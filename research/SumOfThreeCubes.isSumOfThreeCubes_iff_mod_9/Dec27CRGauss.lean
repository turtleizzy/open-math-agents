import Mathlib

/-! An obstruction at the generic point of the disc T = 3U. -/

open Polynomial

namespace ThreeCubesResearch.CR.Gauss

noncomputable abbrev modThree : ℤ[X] →+* (ZMod 3)[X] :=
  Polynomial.mapRingHom (Int.castRingHom (ZMod 3))

private lemma char_three : (3 : (ZMod 3)[X]) = 0 := by
  have h : (3 : ZMod 3) = 0 := by decide
  simpa only [map_ofNat, map_zero] using congrArg (Polynomial.C : ZMod 3 →+* (ZMod 3)[X]) h

/-- A rational square which is a polynomial has a polynomial square root. -/
lemma square_cancel {r d f : (ZMod 3)[X]} (hd : d ≠ 0)
    (h : r ^ 2 = f * d ^ 2) : ∃ s, s ^ 2 = f := by
  have hx : d ^ 2 ∣ r ^ 2 := ⟨f, h.trans (mul_comm _ _)⟩
  obtain ⟨s, hs⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
    (show (2 : ℕ) ≠ 0 by decide)).mp hx
  refine ⟨s, mul_left_cancel₀ (pow_ne_zero 2 hd) ?_⟩
  rw [← mul_pow, ← hs, h, mul_comm]

/-- In characteristic three, differentiating would force p³+U to divide p². -/
theorem no_square (p s : (ZMod 3)[X]) (hp : p ≠ 0)
    (h : s ^ 2 = p * (p ^ 3 + X)) : False := by
  have hf : derivative (p ^ 3 + X) = 1 := by
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [derivative_add, derivative_pow, derivative_X]
    simp [h3]
  have hd := congrArg derivative h
  rw [derivative_pow, derivative_mul, hf, mul_one] at hd
  have he : 2 * s * derivative s = derivative p * (p ^ 3 + X) + p := by
    simpa only [Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one] using hd
  have hdiv : p ^ 3 + X ∣ p ^ 2 := by
    refine ⟨4 * p * derivative s ^ 2 - derivative p * (2 * p + derivative p * (p ^ 3 + X)), ?_⟩
    linear_combination -(2 * s * derivative s + derivative p * (p ^ 3 + X) + p) * he
      + 4 * derivative s ^ 2 * h
  have hdeg := natDegree_le_of_dvd hdiv (pow_ne_zero 2 hp)
  rw [natDegree_pow] at hdeg
  by_cases hz : p.natDegree = 0
  · rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_X, natDegree_pow, hz]
                                                   decide), natDegree_X, hz] at hdeg
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_pow]
                                                  omega), natDegree_pow] at hdeg
    omega

/-- The three reduced coordinates would give a square whose size after
differentiation contradicts its degree. -/
theorem no_reduction (a b d p : (ZMod 3)[X]) (hd : d ≠ 0)
    (hs : a + b = d * p) (hm : a * b * (a + b) + X * d ^ 3 = 0) : False := by
  have hc : a * b * p + X * d ^ 2 = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination hm - a * b * hs
  have hp : p ≠ 0 := by
    intro hz
    simp [hz, hd, X_ne_zero] at hc
  have he : (p * (a - b)) ^ 2 = (p * (p ^ 3 + X)) * d ^ 2 := by
    linear_combination p ^ 2 * (a + b + d * p) * hs - 4 * p * hc
      + p * X * d ^ 2 * char_three
  obtain ⟨s, h⟩ := square_cancel hd he
  exact no_square p s hp h

private lemma three_dvd (F : ℤ[X]) (h : modThree F = 0) : (3 : ℤ[X]) ∣ F := by
  rw [show (3 : ℤ[X]) = C (3 : ℤ) by rw [map_ofNat], C_dvd_iff_dvd_coeff]
  intro i
  have hi := congrArg (fun f : (ZMod 3)[X] => f.coeff i) h
  change (F.map (Int.castRingHom (ZMod 3))).coeff i = (0 : (ZMod 3)[X]).coeff i at hi
  rw [coeff_zero, coeff_map] at hi
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hi

/-- Cubing the first-order congruence makes the difference divisible by nine. -/
theorem reduction (A B C D : ℤ[X]) (h : A ^ 3 + B ^ 3 = C ^ 3 + 3 * X * D ^ 3) :
    modThree A + modThree B = modThree C ∧
    modThree A * modThree B * (modThree A + modThree B) + X * modThree D ^ 3 = 0 := by
  have he := congrArg modThree h
  rw [_root_.map_add, _root_.map_add, _root_.map_pow, _root_.map_pow,
      _root_.map_pow, _root_.map_mul, _root_.map_mul, map_ofNat, char_three,
      zero_mul, zero_mul, add_zero] at he
  have h0 : (modThree A + modThree B - modThree C) ^ 3 = 0 := by
    linear_combination he + (modThree A + modThree B) *
      (modThree A * modThree B - (modThree A + modThree B) * modThree C + modThree C ^ 2) *
      char_three
  have hr := (pow_eq_zero_iff (show 3 ≠ (0 : ℕ) by decide)).mp h0
  refine ⟨sub_eq_zero.mp hr, ?_⟩
  obtain ⟨R, hR⟩ := three_dvd (A + B - C) (by rw [_root_.map_sub, _root_.map_add, hr])
  have h9 : A * B * (A + B) + X * D ^ 3 = 3 * R * (C ^ 2 + 3 * C * R + 3 * R ^ 2) := by
    apply mul_left_cancel₀ (show (3 : ℤ[X]) ≠ 0 by
      rw [show (3 : ℤ[X]) = Polynomial.C (3 : ℤ) by rw [map_ofNat], Polynomial.C_ne_zero]
      norm_num)
    linear_combination ((A + B) ^ 2 + (A + B) * (C + 3 * R) + (C + 3 * R) ^ 2) * hR - h
  have hu := congrArg modThree h9
  have hx : modThree X = X := Polynomial.map_X _
  simpa only [_root_.map_add, _root_.map_mul, _root_.map_pow, map_ofNat, hx,
    char_three, zero_mul] using hu

/-- There is no linear-target section with a unit Gauss denominator and
one coordinate reducing to a polynomial. Other coordinates may have poles. -/
theorem gauss_obstruction (A B C D : ℤ[X])
    (h : A ^ 3 + B ^ 3 = C ^ 3 + 3 * X * D ^ 3) (hd : modThree D ≠ 0) :
    ¬ modThree D ∣ modThree C := by
  rintro ⟨p, hp⟩
  obtain ⟨h₁, h₂⟩ := reduction A B C D h
  exact no_reduction _ _ _ _ hd (h₁.trans hp) h₂

#print axioms gauss_obstruction

/-- The associated curve over the rational function field in characteristic
three has no point with nonzero last coordinate. Differentiation forces
a common factor whenever the middle coordinate is nonconstant. -/
theorem no_artin_schreier (b r d : (ZMod 3)[X]) (hd : d ≠ 0)
    (h : b ^ 3 - r ^ 2 * b = X * d ^ 3) : False := by
  by_cases hr : r.natDegree = 0
  · have h₁ : (b ^ 3 - r ^ 2 * b).natDegree = 1 + 3 * d.natDegree := by
      rw [h, natDegree_mul X_ne_zero (pow_ne_zero _ hd), natDegree_X, natDegree_pow]
    have h₂ := natDegree_mul_le (p := r ^ 2) (q := b)
    rw [natDegree_pow, hr] at h₂
    by_cases hb : b.natDegree = 0
    · have h₃ := natDegree_sub_le (b ^ 3) (r ^ 2 * b)
      rw [h₁, natDegree_pow] at h₃
      omega
    · rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_pow]
                                                    omega), natDegree_pow] at h₁
      omega
  have he := congrArg derivative h
  rw [derivative_sub, derivative_mul, derivative_mul, derivative_X] at he
  simp only [derivative_pow, Nat.cast_ofNat, C_ofNat, char_three, zero_mul, mul_zero,
    one_mul, add_zero, Nat.reduceSub, pow_one] at he
  have hr₁ : r ∣ d ^ 3 := by
    refine ⟨-(2 * derivative r * b + r * derivative b), ?_⟩
    linear_combination -he
  have hr₂ : r ∣ b ^ 3 := by
    obtain ⟨w, hw⟩ := hr₁
    refine ⟨r * b + X * w, ?_⟩
    linear_combination h + X * hw
  obtain ⟨q, hq, r', hq'⟩ := exists_irreducible_of_natDegree_pos (Nat.pos_of_ne_zero hr)
  obtain ⟨b', hb'⟩ := hq.prime.dvd_of_dvd_pow ((show q ∣ r from ⟨_, hq'⟩).trans hr₂)
  obtain ⟨d', hd'⟩ := hq.prime.dvd_of_dvd_pow ((show q ∣ r from ⟨_, hq'⟩).trans hr₁)
  have hn : d' ≠ 0 := by
    intro hz
    apply hd
    rw [hd', hz, mul_zero]
  have h' : b' ^ 3 - r' ^ 2 * b' = X * d' ^ 3 := by
    rw [hq', hb', hd'] at h
    apply mul_left_cancel₀ (pow_ne_zero 3 hq.ne_zero)
    linear_combination h
  exact no_artin_schreier b' r' d' hn h'
termination_by d.natDegree
decreasing_by
  rw [hd', natDegree_mul hq.ne_zero hn]
  exact Nat.lt_add_of_pos_left hq.natDegree_pos

/-- Every common integral-polynomial denominator of a section of the
linear-target family over T = 3U vanishes identically modulo three. -/
theorem denominator (A B C D : ℤ[X])
    (h : A ^ 3 + B ^ 3 = C ^ 3 + 3 * X * D ^ 3) : (3 : ℤ[X]) ∣ D := by
  apply three_dvd
  by_contra hd
  obtain ⟨_, hm⟩ := reduction A B C D h
  apply no_artin_schreier (modThree B) (modThree A - modThree B) _ hd
  linear_combination modThree A * modThree B ^ 2 * char_three - hm

#print axioms denominator

end ThreeCubesResearch.CR.Gauss
