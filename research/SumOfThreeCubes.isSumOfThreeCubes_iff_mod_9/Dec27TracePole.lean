import Dec27TraceEliminant
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.RatFunc.Valuation

/-! Reduction of the reciprocal polynomial at a pole of all three conjugates. -/
namespace ThreeCubesResearch.CoordTrace

theorem map_test {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c u v w : R) : f (resultantTest c u v w 1) =
    resultantTest (f c) (f u) (f v) (f w) 1 := by
  unfold resultantTest
  simp only [map_pow,map_mul,map_add,map_sub,map_neg,map_one,map_ofNat]

theorem pole {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (p : Valuation K Γ) {c u v w : K} (hc : p c≤1)
    (hu : p u<1) (hv : p v<1) (hw : p w<1) :
    resultantTest c u v w 1 ≠ 0 := by
  let R := p.valuationSubring
  let I := IsLocalRing.maximalIdeal R
  let f := Ideal.Quotient.mk I
  let i : R →+* K := R.subtype
  let a : R := ⟨c,hc⟩
  let b : R := ⟨u,hu.le⟩
  let e : R := ⟨v,hv.le⟩
  let d : R := ⟨w,hw.le⟩
  have eb : f b=0 := Ideal.Quotient.eq_zero_iff_mem.mpr ((p.mem_maximalIdeal_iff).mpr hu)
  have ee : f e=0 := Ideal.Quotient.eq_zero_iff_mem.mpr ((p.mem_maximalIdeal_iff).mpr hv)
  have ed : f d=0 := Ideal.Quotient.eq_zero_iff_mem.mpr ((p.mem_maximalIdeal_iff).mpr hw)
  intro h
  have hr : resultantTest a b e d 1=0 := by
    apply (show Function.Injective i from fun _ _ he => Subtype.ext he)
    rw [map_test,map_zero]
    exact h
  have hf := congrArg f hr
  rw [map_test,map_zero,eb,ee,ed,test_at_zero] at hf
  exact neg_ne_zero.mpr one_ne_zero hf

theorem weight {R : Type*} [CommRing R] (c u v w k : R) :
    resultantTest (c*k^3) u v w 1=resultantTest c (u*k^2) (v*k^4) (w*k^6) 1 := by
  unfold resultantTest
  ring

#print axioms pole
#print axioms weight
end ThreeCubesResearch.CoordTrace
