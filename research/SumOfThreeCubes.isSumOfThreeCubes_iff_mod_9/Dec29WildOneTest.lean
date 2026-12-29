import Dec29WildOneModel

/-! A divisibility formulation of the power series obstruction. -/
namespace ThreeCubesResearch.WildOne

open PowerSeries
local notation "F" => ZMod 3
local notation "Z3" => Zsqrtd ((3:ℕ):ℤ)
local notation "rt" => (Zsqrtd.sqrtd : Z3)
local notation "O" => PowerSeries Z3
local notation "K" => PowerSeries (ZMod 3)

theorem digit_at_zero (u : O) :
    constantCoeff (jet1 u) = digit1 (constantCoeff u) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_jet1, coeff_zero_eq_constantCoeff_apply]

attribute [local instance] nonsquare_three

theorem constant_test (a : Z3) (h : rt ∣ a) :
    digit1 a = 0 ↔ rt^2 ∣ a := by
  obtain ⟨v,rfl⟩ := h
  have hn : rt ≠ 0 := by decide
  rw [pow_two, mul_dvd_mul_iff_left hn, digit1_mul, show digit0 rt = 0 by decide,
    show digit1 rt = 1 by decide, zero_mul, one_mul, zero_add, constant_kernel]

/-- Four series in ℤ[√3][[t]]. The first two must be nonzero
modulo √3. The other tests concern only the constant coefficients. -/
theorem test (A B V N : O) (ha : ¬ C rt ∣ A) (hb : ¬ C rt ∣ B)
    (ha0 : rt^3 ∣ constantCoeff A) (hb0 : rt ∣ constantCoeff B)
    (hb1 : ¬ rt^2 ∣ constantCoeff B) (hv0 : rt^2 ∣ constantCoeff V) :
    4 * (A^2*B + V^3) + C rt^2 * (-B^3 + 4*B^2*V - 4*B*V^2) ≠ C rt^5 * N := by
  apply series_obstruction A B V N (mt (series_kernel A).mp ha) (mt (series_kernel B).mp hb)
  · obtain ⟨w, hw⟩ := ha0
    have hd : X ∣ A - C rt^3 * C w := by
      rw [X_dvd_iff, map_sub, map_mul, map_pow, constantCoeff_C, constantCoeff_C, hw,
        sub_self]
    obtain ⟨u, hu⟩ := hd
    exact ⟨C w, u, by linear_combination hu⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    exact (constant_kernel _).mpr hb0
  · rw [digit_at_zero]
    exact (constant_test _ ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans ha0)).mpr
      ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans ha0)
  · rw [digit_at_zero]
    exact mt (constant_test _ hb0).mp hb1
  · rw [digit_at_zero]
    exact (constant_test _ ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hv0)).mpr hv0

#print axioms test

end ThreeCubesResearch.WildOne
