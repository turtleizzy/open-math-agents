import Dec27TurnPoint
import Dec27ReciprocalGlobal

/-! The real place and the growing gap between integer cubes. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn

variable {d n z r s t p c : ℤ}

theorem real_point (hd : d=p*c) (hc : c≠0) (hd0 : d≠0) (hh : H t s d≠0) (r : ℤ) :
    Soluble ℝ d r s t p := by
  let a : ℝ := ↑(d*s^3)
  let b : ℝ := ↑(d^2*t^3)
  have e : a≠b := by
    intro h
    have h' : d*s^3=d^2*t^3 := Int.cast_injective (α:=ℝ) h
    apply mul_ne_zero hd0 hh
    unfold H
    linear_combination -h'
  let f := Real.nthRoot 3 (a-1)
  let g := Real.nthRoot 3 (b-1)
  have hf : f^3=a-1 := Real.pow_nthRoot _ (.inr (by decide))
  have hg : g^3=b-1 := Real.pow_nthRoot _ (.inr (by decide))
  have hj : f^2+f*g+g^2≠0 := by
    intro h
    apply e
    linear_combination hg-hf+(f-g)*h
  have hn : (c:ℝ)≠0 := Int.cast_ne_zero.mpr hc
  exact soluble_of_pair r hd hc isUnit_one (IsUnit.mk0 _ (div_ne_zero hj hn))
    (show (1:ℝ)^3+f^3=a by linear_combination hf)
    (show (1:ℝ)^3+g^3=b by linear_combination hg) (mul_div_cancel₀ _ hn).symm

theorem noncube_shift (hn : n≠0) (hz : n.natAbs+2<z.natAbs) : Noncube (n-z^3) := by
  intro x hx
  have he : n=(z+x)*(z^2-z*x+x^2) := by linear_combination hx
  have h := Int.natAbs_le_of_dvd_ne_zero (show z^2-z*x+x^2∣n from
    ⟨z+x,by rw [he,mul_comm]⟩) hn
  have hl : (n.natAbs:ℤ)<z^2-z*x+x^2 := by
    rcases (show z≤ -((n.natAbs:ℤ)+2) ∨ (n.natAbs:ℤ)+2≤z by omega) with h|h
    · nlinarith only [h,sq_nonneg (z-2*x),sq_nonneg (z+1)]
    · nlinarith only [h,sq_nonneg (z-2*x),sq_nonneg (z-1)]
  omega

#print axioms real_point
#print axioms noncube_shift
end ThreeCubesResearch.ReciprocalPlane.Turn
