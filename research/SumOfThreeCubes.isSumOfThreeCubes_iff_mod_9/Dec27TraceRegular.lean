import Dec27TraceLine
import Dec27TracePole

/-! A polynomial divisibility criterion for the trace on a cubic base change.
The three strict inequalities encode poles at infinity in scaled coordinates. -/
namespace ThreeCubesResearch.CoordTrace
open Polynomial
open scoped Classical

theorem scale_at_infinity (n : ℤ) :
    RatFunc.inftyValuation ℚ (4*baseD n / RatFunc.X^3) = 1 := by
  let p : ℚ[X] := 4*(C (n:ℚ)-X^3)
  have he : algebraMap ℚ[X] (RatFunc ℚ) p=4*baseD n := by
    unfold p baseD
    rw [map_mul,map_ofNat]
  have hp : p.natDegree=3 := by
    unfold p
    rw [natDegree_mul (by norm_num) (by
      intro h
      have hh : (C (n:ℚ)-X^3).natDegree=3 := by
        rw [←neg_sub,natDegree_neg,natDegree_X_pow_sub_C]
      rw [h,natDegree_zero] at hh; contradiction)]
    rw [←neg_sub,natDegree_neg,natDegree_X_pow_sub_C]
    simp
  have hp0 : p≠0 := by intro h; simp [h] at hp
  rw [← he,Valuation.map_div,map_pow,RatFunc.inftyValuation.X,
    RatFunc.inftyValuation_apply,RatFunc.inftyValuation.polynomial ℚ hp0,hp,
    ← WithZero.exp_nsmul]
  norm_num

theorem line_at_pole {n : ℤ} (hn : 3∣n) (h9 : ¬9∣n)
    {a b c s t u : RatFunc ℚ}
    (h : cubic s t u ∣ intersect a b c (4*baseD n)) (hu : u≠0)
    (h1 : RatFunc.inftyValuation ℚ (-t/u*RatFunc.X^2)<1)
    (h2 : RatFunc.inftyValuation ℚ (s/u*RatFunc.X^4)<1)
    (h3 : RatFunc.inftyValuation ℚ (-1/u*RatFunc.X^6)<1) :
    a=0 ∧ s=b^2 ∧ t= -2*b*c ∧ u=c^2-(4*baseD n)^2 := by
  have ht := pole _ (scale_at_infinity n).le h1 h2 h3
  rw [← weight,div_mul_cancel₀ _ (pow_ne_zero 3 RatFunc.X_ne_zero)] at ht
  exact line hn h9 h hu ht

#print axioms line_at_pole
end ThreeCubesResearch.CoordTrace
