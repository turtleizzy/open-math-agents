import Dec26GUSplitProduct
import Mathlib.Data.ZMod.Basic

/-! Levels of valuation two at three require another construction. -/

namespace ThreeCubesResearch.GUSplit

theorem nine_obstruction {n : ℤ} (pt : Source n) (hn : 9 ∣ n) : 27 ∣ n := by
  obtain ⟨b,c,d,h,a,_,_,_,_,eq⟩ := pt
  have res : (4:ZMod 9)*b^3=((d:ZMod 9)^2*h)^3 := by
    obtain ⟨k,hk⟩ := hn
    have dv : (9:ℤ) ∣ 4*b^3-(d^2*h)^3 := by
      refine ⟨4*k-h*b^2*c^2,?_⟩
      unfold Level at eq
      linear_combination -eq + 4*hk
    have mod9 := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*b^3-(d^2*h)^3) 9).mpr dv
    push_cast at mod9
    exact sub_eq_zero.mp mod9
  have check : ∀ x y : ZMod 9, 4*x^3=y^3 → x^3=0 ∧ y^3=0 := by decide
  obtain ⟨hb,hs⟩ := check _ _ res
  have ds : (3:ℤ) ∣ d^2*h := by
    apply Int.prime_three.dvd_of_dvd_pow (n:=3)
    refine dvd_trans (by decide : (3:ℤ) ∣ 9) ?_
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((d^2*h)^3) 9).mp (by push_cast; exact hs)
  have db : (3:ℤ) ∣ b := by
    apply Int.prime_three.dvd_of_dvd_pow (n:=3)
    refine dvd_trans (by decide : (3:ℤ) ∣ 9) ?_
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (b^3) 9).mp (by push_cast; exact hb)
  obtain ⟨u,hu⟩ := db
  obtain ⟨v,hv⟩ := ds
  have ex : 4*n=27*(4*u^3+3*h*u^2*c^2-v^3) := by
    unfold Level at eq
    rw [hu,show d^6*h^3=(d^2*h)^3 by ring,hv] at eq
    linear_combination eq
  omega

/-- Negating the second output of a row gives a different level.
This family has row parameter t = -1. -/
theorem reflected (u v : ℤ) :
    (u+4*v)^3+(2*u-v)^3+(6*v)^3=9*(u^3+6*u*v^2+31*v^3) ∧
    Row (-((2*u-v)+ -(u+4*v))) ((2*u-v)- -(u+4*v)) (6*v) (3*u-9*v) (-1) := by
  constructor
  · ring
  · unfold Row
    push_cast
    constructor <;> ring

#print axioms nine_obstruction
#print axioms reflected

end ThreeCubesResearch.GUSplit
