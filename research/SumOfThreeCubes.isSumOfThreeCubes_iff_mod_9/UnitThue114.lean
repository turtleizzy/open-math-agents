import FareyThue
import Mathlib.NumberTheory.Padics.Hensel

/-! A concrete binary cubic whose unit values give integral solutions for
114. The rational center is [-2681:-1880:3139:353]. -/

namespace ThreeCubesResearch.UnitThue114

open BinaryTangent PrimeDenominatorForms SumOfThreeCubes Polynomial

def den {R : Type*} [CommRing R] (x y : R) : R :=
  cubic 240751911 (-1100017888) 2060990088 (-2032135496) x y

theorem represents (x y : ℤ) : IsSumOfThreeCubes ((den x y)^3*114) := by
  refine ⟨cubic 1195097439 (-5630794494) 11976005034 (-6646908058) x y,
    cubic (-107607122) (-2430587268) 7814720910 (-9316334320) x y,
    cubic (-486106633) 3393500526 (-8568052266) 5260834202 x y,?_⟩
  unfold den cubic
  ring

theorem of_unit (x y : ℤ) (h : den x y=1 ∨ den x y= -1) : IsSumOfThreeCubes (114:ℤ) := by
  rcases h with h | h
  · simpa [h] using represents x y
  · have h' : den (-x) (-y)=1 := by
      unfold den cubic at *
      linear_combination -h
    simpa [h'] using represents (-x) (-y)

private theorem inc : Monotone (FareyThue.univariate 240751911 (-1100017888) 2060990088 (-2032135496)) :=
  FareyThue.monotone (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem farey_check :
    FareyThue.check 240751911 (-1100017888) 2060990088 (-2032135496) (10^300) 3722 2 1 3 1=true := by
  decide +kernel

/-- There are no unit values through a parameter denominator of 10^300 in
absolute value. This bound is for the displayed integral cubic form. -/
theorem large_parameter (x y : ℤ) (hu : den x y=1 ∨ den x y= -1) : 10^300 < |y| := by
  by_contra! h
  have exclude (u v : ℤ) (hv : 0<v) (hN : v≤10^300) : ¬(-1≤den u v ∧ den u v≤1) :=
    FareyThue.excludes inc 3722 2 (by decide) (by decide) farey_check u v hv hN
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have e : den (-x) (-y)= -den x y := by unfold den cubic; ring
    rw [abs_of_neg hy] at h
    apply exclude (-x) (-y) (by omega) h
    rw [e]; omega
  · subst y
    have e : den x 0=240751911*x^3 := by simp [den,cubic]
    rw [e] at hu
    omega
  · rw [abs_of_pos hy] at h
    exact exclude x y hy h (by omega)

private theorem hensel_cube {p : ℕ} [Fact p.Prime] (c u : ℤ)
    (h : ‖((c*u^3-1:ℤ) : ℤ_[p])‖ < ‖((3*c*u^2:ℤ) : ℤ_[p])‖^2) :
    ∃ z : ℤ_[p], (c:ℤ_[p])*z^3=1 := by
  let f : ℤ[X] := C c*X^3-1
  have en : aeval (u:ℤ_[p]) (3:ℤ[X])=(3:ℤ_[p]) := map_ofNat _ _
  have he : ‖f.aeval (u:ℤ_[p])‖ < ‖f.derivative.aeval (u:ℤ_[p])‖^2 := by
    simpa [f,en,derivative_sub,derivative_mul,derivative_pow,mul_comm,mul_left_comm,mul_assoc] using h
  obtain ⟨z,hz,_⟩ := hensels_lemma he
  exact ⟨z,sub_eq_zero.mp (by simpa [f] using hz)⟩

private theorem unit_axis {p : ℕ} [Fact p.Prime] (c : ℤ) (hc : (p:ℤ) ∣ c-1)
    (h3 : IsCoprime (3*c) (p:ℤ)) : ∃ z : ℤ_[p], (c:ℤ_[p])*z^3=1 := by
  apply hensel_cube (u:=1)
  simp only [one_pow,mul_one]
  rw [PadicInt.norm_intCast_eq_one_iff.2 h3,one_pow]
  exact (PadicInt.norm_int_lt_one_iff_dvd _).2 hc

theorem at_two : ∃ x y : ℤ_[2], den x y=1 := by
  obtain ⟨z,h⟩ := unit_axis (p:=2) 240751911 (by decide) (by norm_num [Int.isCoprime_iff_gcd_eq_one])
  exact ⟨z,0,by simpa [den,cubic] using h⟩

local instance sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem at_seven : ∃ x y : ℤ_[7], den x y=1 := by
  obtain ⟨z,h⟩ := unit_axis (p:=7) (-2032135496) (by decide) (by norm_num [Int.isCoprime_iff_gcd_eq_one])
  exact ⟨0,z,by simpa [den,cubic] using h⟩

theorem at_three : ∃ x y : ℤ_[3], den x y=1 := by
  let c : ℤ := -2032135496
  have hc : ‖(c:ℤ_[3])‖=1 := PadicInt.norm_intCast_eq_one_iff.2 (by decide +kernel)
  have hp3 : ‖(3:ℤ_[3])‖=(3:ℝ)⁻¹ := PadicInt.norm_p
  have h7 : ‖(7:ℤ_[3])‖=1 := PadicInt.norm_intCast_eq_one_iff.2 (by norm_num [Int.isCoprime_iff_gcd_eq_one])
  have hpow : ‖((c*7^3-1:ℤ):ℤ_[3])‖≤(3:ℝ)^(-(3:ℕ):ℤ) :=
    PadicInt.norm_int_le_pow_iff_dvd.2 (by decide)
  obtain ⟨z,hz⟩ := hensel_cube (p:=3) c 7 (by
    simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_pow,norm_mul,norm_pow,hc,h7,hp3]
    norm_num at hpow ⊢
    linarith)
  refine ⟨0,z,?_⟩
  simpa [den,cubic,c] using hz

end ThreeCubesResearch.UnitThue114
