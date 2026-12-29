import Dec29WildOneSeries

/-! Power series over the quadratic order realize all the digit hypotheses. -/
namespace ThreeCubesResearch.WildOne

open PowerSeries
local notation "F" => ZMod 3
local notation "Z3" => Zsqrtd ((3:ℕ):ℤ)
local notation "rt" => (Zsqrtd.sqrtd : Z3)
local notation "O" => PowerSeries Z3
local notation "K" => PowerSeries (ZMod 3)

theorem series_kernel (u : O) : PowerSeries.map digit0 u = 0 ↔ C rt ∣ u := by
  constructor
  · intro h
    have hc (n : ℕ) : ∃ v : Z3, coeff n u = rt * v := by
      apply (constant_kernel _).mp
      rw [← coeff_map, h, map_zero]
    choose v hv using hc
    refine ⟨PowerSeries.mk v, ?_⟩
    apply PowerSeries.ext
    intro i
    rw [coeff_C_mul, coeff_mk, hv]
  · rintro ⟨w,rfl⟩
    rw [map_mul, map_C, show digit0 rt = 0 by decide, map_zero, zero_mul]

theorem series_center (u : O) (h : constantCoeff (PowerSeries.map digit0 u) = 0) :
    ∃ v w : O, u = C rt * v + X*w := by
  obtain ⟨g,hg⟩ := X_dvd_iff.mpr h
  obtain ⟨w, hw⟩ := PowerSeries.map_surjective digit0 surj0 g
  have ht : C rt ∣ u-X*w := by
    rw [← series_kernel, map_sub, map_mul, map_X, hw, hg, sub_self]
  obtain ⟨v,hv⟩ := ht
  exact ⟨v,w,sub_eq_iff_eq_add.mp hv⟩

noncomputable def model : Jet O K where
  p := C rt
  hp := by
    intro h
    have ha := congrArg jet1 h
    rw [jet_rt, map_zero] at ha
    exact one_ne_zero ha
  sq := rt_sq
  r := PowerSeries.map digit0
  surj := PowerSeries.map_surjective digit0 surj0
  ker := series_kernel
  d := jet1
  prod := jet_mul
  dp := jet_rt
  e := constantCoeff
  x := X
  hx := by rw [map_X]; exact X_ne_zero
  ex := by rw [map_X, constantCoeff_X]
  zero := series_center

attribute [local instance] nonsquare_three

local instance series_char : CharP K 3 where
  cast_eq_zero_iff n := by
    have hh : (↑n : K) = 0 ↔ (↑n : F) = 0 := by
      simpa only [map_natCast, map_zero] using (C_injective (R := F)).eq_iff (a := (↑n : F)) (b := 0)
    exact hh.trans (CharP.cast_eq_zero_iff F 3 n)

/-- A concrete obstruction for four ordinary power series over ℤ[√3]. -/
theorem series_obstruction (A B V N : O)
    (ha : PowerSeries.map digit0 A ≠ 0) (hb : PowerSeries.map digit0 B ≠ 0)
    (a3 : ∃ u v : O, A = C rt^3 * u + X * v)
    (b0 : constantCoeff (PowerSeries.map digit0 B) = 0)
    (a1 : constantCoeff (jet1 A) = 0) (b1 : constantCoeff (jet1 B) ≠ 0)
    (v1 : constantCoeff (jet1 V) = 0) :
    scaled (C rt) A B V ≠ C rt^5 * N := by
  intro eq
  exact no_one (J := model) (A := A) (B := B) (V := V) (N := N)
    ⟨eq, ha, hb, a3, b0, a1, b1, v1⟩

#print axioms model
#print axioms series_obstruction

end ThreeCubesResearch.WildOne
