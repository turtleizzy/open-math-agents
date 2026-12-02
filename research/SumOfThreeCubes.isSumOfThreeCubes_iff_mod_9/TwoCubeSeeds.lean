module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! Rational two-cube points on the fixed surface provide an infinite
elliptic-curve source of examples, but their denominators at three prevent
their tangent planes from containing affine integer solutions. -/

namespace ThreeCubesResearch.TwoCubeSeeds


private def down : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3∣9) (ZMod 3)

private theorem modulus : ∀ a b d : ZMod 9,
    (a^3+b^3=3*d^3 ∨ a^3+b^3=6*d^3) → down d=0 := by decide +kernel

public theorem denominator_at_three {n a b d : ℤ} (hn : n≡3 [ZMOD 9] ∨ n≡6 [ZMOD 9])
    (h : a^3+b^3=n*d^3) : 3∣d := by
  have e := congrArg (fun r : ℤ => (r:ZMod 9)) h
  simp only [Int.cast_add,Int.cast_pow,Int.cast_mul] at e
  have mh : (n:ZMod 9)=3 ∨ (n:ZMod 9)=6 :=
    hn.imp ((ZMod.intCast_eq_intCast_iff _ _ 9).2) ((ZMod.intCast_eq_intCast_iff _ _ 9).2)
  have mm := modulus (a:ZMod 9) (b:ZMod 9) (d:ZMod 9) (by
    rcases mh with h|h
    · left; simpa only [h] using e
    · right; simpa only [h] using e)
  rw [map_intCast] at mm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd d 3).mp mm

public theorem seed_114 : (9109/1878:ℚ)^3+(-901/1878:ℚ)^3=114 := by norm_num

end ThreeCubesResearch.TwoCubeSeeds
