import Dec29WildThreeCubes

/-! A primitive triple of order three at the center, with cube sum divisible by the eleventh power. -/
namespace ThreeCubesResearch.WildThree

open PowerSeries WildOne
local notation "F" => ZMod 3
local notation "Z3" => Zsqrtd ((3:ℕ):ℤ)
local notation "rt" => (Zsqrtd.sqrtd : Z3)
local notation "O" => PowerSeries Z3
local notation "Fseries" => PowerSeries (ZMod 3)
local notation "p₀" => (C rt : O)
attribute [local instance] nonsquare_three

theorem nonzero : ¬ p₀ ∣ first p₀ X := by
  rw [← series_kernel, (map_all (PowerSeries.map digit0) p₀ X).1, map_X,
    show PowerSeries.map digit0 p₀ = 0 from model.rp]
  have h3 : (3 : Fseries) = 0 := by
    have hh := congrArg (C : F →+* Fseries) (by decide : (3 : F) = 0)
    rwa [map_ofNat, map_zero] at hh
  have hn : (2 : Fseries) ≠ 0 := by
    intro h
    have he := congrArg constantCoeff h
    rw [map_ofNat, map_zero] at he
    revert he
    decide
  have h16 : (16 : Fseries) = 1 := by linear_combination 5*h3
  have hf : f (X : Fseries) ≠ 0 := by
    intro h
    have he := congrArg constantCoeff h
    unfold f at he
    rw [map_add, map_pow, map_one, constantCoeff_X, zero_pow (by decide : 2 ≠ 0),
      map_zero, add_zero] at he
    exact one_ne_zero he
  have hh : h (X : Fseries) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hf
  have hy : y (X : Fseries) ≠ 0 := pow_ne_zero _ hf
  unfold first a A B
  rw [zero_mul, zero_add, h3, zero_mul, add_zero, zero_mul, add_zero, h16, one_mul]
  exact mul_ne_zero hn (mul_ne_zero (pow_ne_zero _ hh) (mul_ne_zero (pow_ne_zero _ hh) hy))

theorem order_three :
    ∃ x y z : O, constantCoeff x = rt^3 ∧ constantCoeff y = rt^3 ∧
      constantCoeff z = -2*rt^3 ∧ p₀^11 ∣ x^3+y^3+z^3 ∧ ¬ p₀ ∣ x := by
  refine ⟨first p₀ X, second p₀ X, third p₀ X, ?_, ?_, ?_, three _ _ rt_sq, nonzero⟩
  · rw [(map_all constantCoeff p₀ X).1, constantCoeff_X, constantCoeff_C]
    exact (values rt (by rw [pow_two, Zsqrtd.dmuld]; norm_num)).1
  · rw [(map_all constantCoeff p₀ X).2.1, constantCoeff_X, constantCoeff_C]
    exact (values rt (by rw [pow_two, Zsqrtd.dmuld]; norm_num)).2.1
  · rw [(map_all constantCoeff p₀ X).2.2, constantCoeff_X, constantCoeff_C]
    exact (values rt (by rw [pow_two, Zsqrtd.dmuld]; norm_num)).2.2

#print axioms order_three

end ThreeCubesResearch.WildThree
