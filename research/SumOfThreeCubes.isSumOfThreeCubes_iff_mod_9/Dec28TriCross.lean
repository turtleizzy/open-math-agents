import Dec28OrientClasses
import Dec28TriRow

/-! Crossing a specified divisor from one norm into exactly one further norm. -/
namespace ThreeCubesResearch.ThreeNorms

open ResidualTransfer

variable {n X Z Y j : ℤ}

structure Cross (n Y X Z j : ℤ) : Prop where
  equal : X ≡ -Y [ZMOD j]
  quadratic : j∣Q (-Z) Y
  cube : j∣(-X)^3-n
  other : IsCoprime j (Q (-X) Y)

theorem cross (h : X ≡ -Y [ZMOD j]) (p : j∣Q X Z) (e : j∣Y^3-n) (c : IsCoprime j Y) :
    Cross n Y X Z j := by
  have g : -X ≡ Y [ZMOD j] := by simpa using h.neg
  have f : Q X Z ≡ Q (-Z) Y [ZMOD j] := by
    rw [show Q X Z=Q (-Z) (-X) by unfold Q;ring]
    exact NormLift.form_congr (Int.ModEq.refl _) g
  refine ⟨h,f.dvd_iff.mp p,Int.modEq_iff_dvd.mp ?_,?_⟩
  · exact (Int.modEq_iff_dvd.mpr e).trans (g.pow 3).symm
  apply cop_mod (c.pow_right (n:=2))
  rw [show Y^2=Q Y Y by unfold Q;ring]
  exact NormLift.form_congr g.symm (Int.ModEq.refl _)

structure Shares (n Y d H X Z a b c : ℤ) : Prop where
  norm : Q X Z=H
  pair : IsCoprime X Z
  common : H∣Y^3-n
  trace : X+Z ≡ d [ZMOD a]
  left : Cross n Y X Z b
  right : Cross n Y Z X c
  error : R n (-X) (-Z) Y = (d-X-Z)*H

#print axioms cross

end ThreeCubesResearch.ThreeNorms
