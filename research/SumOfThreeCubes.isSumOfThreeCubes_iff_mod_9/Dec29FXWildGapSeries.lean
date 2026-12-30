import Dec29FXWildGap
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! The gap on formal power series over principal ideal domains. -/
namespace ThreeCubesResearch.FX.WildGap.Reduction
open PowerSeries

variable {O k : Type*} [CommRing O] [Field k] (r : Reduction O k)

theorem series_ker (x : O⟦X⟧) : map r.f x = 0 ↔ C r.p ∣ x := by
  constructor
  · intro h
    have div (n : ℕ) : ∃ q, coeff n x = r.p*q := by
      apply (r.ker _).mp
      rw [←coeff_map,h,map_zero]
    choose q hq using div
    refine ⟨PowerSeries.mk q,PowerSeries.ext fun n => ?_⟩
    rw [coeff_C_mul,coeff_mk,hq]
  · rintro ⟨q,rfl⟩
    rw [map_mul,map_C,r.uniformizer,map_zero,zero_mul]

noncomputable def series : Reduction O⟦X⟧ k⟦X⟧ where
  p := C r.p
  e := r.e
  w := C r.w
  prime := by
    refine ⟨?_,?_,?_⟩
    · exact fun h => r.prime.ne_zero (C_injective (h.trans (map_zero C).symm))
    · intro unit
      have hu := unit.map (map r.f)
      rw [map_C,r.uniformizer,map_zero] at hu
      exact not_isUnit_zero hu
    · intro x y
      rw [←r.series_ker,←r.series_ker,←r.series_ker,map_mul,mul_eq_zero]
      exact id
  pos := r.pos
  unit := r.unit.map C
  three := by rw [←map_pow,←map_mul,←r.three,map_ofNat]
  f := map r.f
  onto := map_surjective r.f r.onto
  ker := r.series_ker
  total := by
    intro a b
    obtain ⟨c,h|h⟩ := ValuationRing.cond a b
    · exact Or.inl ⟨c,h.symm⟩
    · exact Or.inr ⟨c,h.symm⟩

variable [IsDomain O] [IsPrincipalIdealRing O]

theorem series_gap {x y ν : O⟦X⟧} {l : ℕ}
    (py : map r.f y ≠ 0) (unit : IsUnit ((2:O⟦X⟧)*ν))
    (eq : x^3-y^2= -(C r.p^(2*l)*ν^2)) (hl : 3*r.e < 2*l) :
    r.f (constantCoeff y) ≠ 0 := by
  let := UniqueFactorizationMonoid.toGCDMonoid O⟦X⟧
  have u : IsUnit (map r.f y) := r.series.gap py unit eq hl
  have ne := (isUnit_iff_constantCoeff.mp u).ne_zero
  rwa [←coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff] at ne

#print axioms series_gap
end ThreeCubesResearch.FX.WildGap.Reduction
