import Dec29WildOneTest

/-! Recovering the scaled equation and the opposite pair from the cubic sum. -/
namespace ThreeCubesResearch.WildOne

open PowerSeries
local notation "F" => ZMod 3
local notation "Z3" => Zsqrtd ((3:ℕ):ℤ)
local notation "rt" => (Zsqrtd.sqrtd : Z3)
local notation "O" => PowerSeries Z3
local notation "K" => PowerSeries (ZMod 3)
local notation "p₀" => (C rt : O)
attribute [local instance] nonsquare_three

theorem scaled_eq {x y z b v n : O} (b0 : x+y = p₀*b) (v0 : x+y+z = p₀*v)
    (eq : x^3+y^3+z^3 = p₀^8*n) :
    scaled p₀ (x-y) (2*b) (2*v) = p₀^5*(32*n) := by
  have hp : p₀ ≠ 0 := model.hp
  apply mul_left_cancel₀ (pow_ne_zero 3 hp)
  have iden : p₀^3 * scaled p₀ (x-y) (2*b) (2*v) =
      4 * (p₀^2 * (x-y)^2 * (2*(x+y)) + (2*(x+y+z))^3) +
      p₀^2 * (-(2*(x+y))^3 + 4*(2*(x+y))^2*(2*(x+y+z)) -
        4*(2*(x+y))*(2*(x+y+z))^2) := by
    unfold scaled
    rw [v0, b0]
    ring
  rw [iden, rt_sq]
  linear_combination 32 * eq

theorem opposite {x y z n : O} (hx : ¬ p₀ ∣ x)
    (eq : x^3+y^3+z^3 = p₀^8*n) :
    p₀ ∣ x+y+z ∧ (p₀ ∣ x+y ∨ p₀ ∣ x+z) := by
  have hh : (x+y+z)^3 - p₀^2*((x+y)*(y+z)*(z+x)) = p₀^8*n := by
    rw [rt_sq]
    linear_combination eq
  have hz : PowerSeries.map digit0 p₀ = 0 := model.rp
  have hu := congrArg (PowerSeries.map digit0) hh
  simp only [map_sub, map_pow, map_mul, hz, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 8 ≠ 0), zero_mul, sub_zero] at hu
  have h := (series_kernel _).mp (eq_zero_of_pow_eq_zero hu)
  refine ⟨h, ?_⟩
  obtain ⟨v, hv⟩ := h
  have hl : (x+y)*(y+z)*(z+x) = p₀ * (v^3 - p₀^5*n) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (show p₀ ≠ 0 from model.hp))
    rw [hv] at hh
    linear_combination -hh
  have hc : ¬ p₀ ∣ y+z := by
    intro hc
    exact hx (by convert dvd_sub (show p₀ ∣ x+y+z from ⟨v,hv⟩) hc using 1; ring)
  rw [← series_kernel] at hc
  have hm := congrArg (PowerSeries.map digit0) hl
  rw [map_mul, map_mul, map_mul, hz, zero_mul, add_comm z x] at hm
  rw [← series_kernel, ← series_kernel]
  exact (mul_eq_zero.mp hm).imp_left (fun h => (mul_eq_zero.mp h).resolve_right hc)

theorem second_nonzero {A B V N : O} (ha : ¬ p₀ ∣ A)
    (hb : constantCoeff (jet1 B) ≠ 0)
    (eq : scaled p₀ A B V = p₀^5 * N) : ¬ p₀ ∣ B := by
  rw [← series_kernel] at ha ⊢
  intro hn
  change model.r B = 0 at hn
  change model.r A ≠ 0 at ha
  let _ : CharP K 3 := series_char
  unfold scaled at eq
  change 4*(A^2*B+V^3) + model.p^2 * _ = model.p^5 * N at eq
  have hd := congrArg model.d eq
  have hz : model.d (model.p^5 * N) = 0 := by
    rw [show model.p^5 * N = model.p^2 * (model.p^3*N) by ring, model.second]
  rw [map_add, model.four, model.second, add_zero, map_add, model.cube, add_zero,
    model.prod, map_pow, hn, mul_zero, add_zero, hz] at hd
  have h0 : jet1 B = 0 := (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ ha)
  exact hb (by rw [h0, map_zero])

#print axioms scaled_eq
#print axioms opposite
#print axioms second_nonzero

end ThreeCubesResearch.WildOne
