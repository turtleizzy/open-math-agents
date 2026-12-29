import Dec29WildOneRaw

/-! The obstruction directly in the coefficients of the three original cubes. -/
namespace ThreeCubesResearch.WildOne

open PowerSeries
local notation "F" => ZMod 3
local notation "Z3" => Zsqrtd ((3:ℕ):ℤ)
local notation "rt" => (Zsqrtd.sqrtd : Z3)
local notation "O" => PowerSeries Z3
local notation "K" => PowerSeries (ZMod 3)
local notation "p₀" => (C rt : O)
attribute [local instance] nonsquare_three

def Center (u : Z3) (x : O) : Prop :=
  ∃ i : Z3, constantCoeff x = rt^2*u + rt^3*i

theorem centers {x y z b v : O} {u : Z3} (hu : ¬ rt ∣ u)
    (h : Center u x) (i : Center u y) (j : Center u z)
    (hb : x+y=p₀*b) (hv : x+y+z=p₀*v) :
    rt^3 ∣ constantCoeff (x-y) ∧ rt ∣ constantCoeff (2*b) ∧
    ¬ rt^2 ∣ constantCoeff (2*b) ∧ rt^2 ∣ constantCoeff (2*v) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := i
  obtain ⟨t,ht⟩ := j
  have hn : rt ≠ 0 := by decide
  have h1 := congrArg constantCoeff hb
  have h2 := congrArg constantCoeff hv
  rw [map_add, map_mul, constantCoeff_C, hr, hs] at h1
  rw [map_add, map_add, map_mul, constantCoeff_C, hr, hs, ht] at h2
  have h3 : rt^2 = 3 := by rw [pow_two, Zsqrtd.dmuld]; norm_num
  have b0 : constantCoeff (2*b) = rt * (4*u + 2*rt*(r+s)) := by
    rw [map_mul, map_ofNat]
    apply mul_left_cancel₀ hn
    linear_combination -2*h1
  refine ⟨⟨r-s, ?_⟩, ⟨_, b0⟩, ?_, ⟨2*(rt*u+r+s+t), ?_⟩⟩
  · rw [map_sub, hr, hs]
    ring
  · rw [b0, pow_two rt, mul_dvd_mul_iff_left hn]
    rintro ⟨k, hk⟩
    refine hu ⟨k-rt*u-2*(r+s), ?_⟩
    linear_combination hk + u*h3
  · rw [map_mul, map_ofNat]
    apply mul_left_cancel₀ hn
    linear_combination -2*h2 - 2*rt^2*u*h3

theorem ordered {x y z n : O} {u : Z3} (hu : ¬ rt ∣ u) (hx : ¬ p₀ ∣ x)
    (h : Center u x) (i : Center u y) (j : Center u z)
    (hb : p₀ ∣ x+y) (hv : p₀ ∣ x+y+z)
    (eq : x^3+y^3+z^3 = p₀^8*n) : False := by
  have ha : ¬ p₀ ∣ x-y := by
    intro hm
    have ht : p₀ ∣ 3*x := by rw [← rt_sq]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    apply hx
    convert dvd_sub (dvd_sub ht hb) hm using 1
    ring
  obtain ⟨b,hb⟩ := hb
  obtain ⟨v,hv⟩ := hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := centers hu h i j hb hv
  have hjet : constantCoeff (jet1 (2*b)) ≠ 0 := by
    rw [digit_at_zero]
    exact mt (constant_test _ h₂).mp h₃
  have scaled0 := scaled_eq hb hv eq
  have hn := second_nonzero ha hjet scaled0
  exact test _ _ _ _ ha hn h₁ h₂ h₃ h₄ scaled0

/-- If three series have the same nonzero leading center coefficient
at order two and their cube sum vanishes through order seven, each
series is divisible by the square root of three. -/
theorem all_divisible {x y z : O} {u : Z3} (hu : ¬ rt ∣ u)
    (h : Center u x) (i : Center u y) (j : Center u z)
    (div : p₀^8 ∣ x^3+y^3+z^3) : p₀ ∣ x ∧ p₀ ∣ y ∧ p₀ ∣ z := by
  obtain ⟨n,eq⟩ := div
  have step (a b c : O) (ha : Center u a) (hb : Center u b) (hc : Center u c)
      (e : a^3+b^3+c^3 = p₀^8*n) : p₀ ∣ a := by
    by_contra hn
    obtain ⟨hv, hu' | hu'⟩ := opposite hn e
    · exact ordered hu hn ha hb hc hu' hv e
    · rw [add_right_comm] at hv e
      exact ordered hu hn ha hc hb hu' hv e
  exact ⟨step x y z h i j eq, step y x z i h j (by rwa [add_comm (y^3) (x^3)]),
    step z x y j h i (by rw [add_assoc, add_comm]; exact eq)⟩

#print axioms all_divisible

end ThreeCubesResearch.WildOne
