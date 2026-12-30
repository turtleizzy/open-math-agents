import Dec30NXQOpen

/-! A condition invisible at a single prime on the cubic surface arising from a Pell move. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual CubicJacobi CubicLocal CubicFrobenius QuadraticAlgebra

set_option maxHeartbeats 2000000

namespace Tangent

variable {a b d : ℤ}

theorem char9 (z : ℤ) : ((z:ZMod 9)=0 ↔ 9∣z) := by
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd z 9

theorem char3 (z : ℤ) : (3*(z:ZMod 9)=0 ↔ 3∣z) := by
  have h := char9 (3*z)
  push_cast at h
  rw [h]
  omega

theorem unit (e : (a-b)*(a*b-1)=d^3) (h : ¬3∣a-b) :
    (a-b)%9=1 ∨ (a-b)%9=8 := by
  have q := congrArg (Int.cast (R:=ZMod 9)) e
  push_cast at q
  rw [←char3,Int.cast_sub] at h
  by_cases k : 3∣a+b
  · rw [←char3,Int.cast_add] at k
    have v := (show ∀ r s t : ZMod 9, (r-s)*(r*s-1)=t^3 → 3*(r-s)≠0 →
      3*(r+s)=0 → r-s=1 ∨ r-s=8 by decide +kernel) _ _ _ q h k
    rw [←Int.cast_sub,←Int.cast_one,←Int.cast_ofNat (n:=8),ZMod.intCast_eq_intCast_iff',
      ZMod.intCast_eq_intCast_iff'] at v
    norm_num at v
    omega
  apply (near_of e k).tame
  rw [←char3,Int.cast_add] at k
  dsimp [L]
  rw [←char3]
  push_cast
  exact (show ∀ r s t : ZMod 9, (r-s)*(r*s-1)=t^3 → 3*(r-s)≠0 →
    3*(r+s)≠0 → 3*(r-s+2*t)≠0 by decide +kernel) _ _ _ q h k

theorem once (e : (a-b)*(a*b-1)=d^3) (h : 3∣a-b) (j : ¬9∣a-b) :
    9∣d-(a-b) := by
  have q := congrArg (Int.cast (R:=ZMod 9)) e
  push_cast at q
  have v : ¬3∣a+b := by
    rw [←char3,Int.cast_sub] at h
    rw [←char9,Int.cast_sub] at j
    rw [←char3,Int.cast_add]
    exact (show ∀ r s t : ZMod 9, (r-s)*(r*s-1)=t^3 → 3*(r-s)=0 →
      r-s≠0 → 3*(r+s)≠0 by decide +kernel) _ _ _ q h j
  have f := (near_of e v).wild h j
  dsimp [L] at f
  omega

#check unit
#check once
#print axioms unit
#print axioms once
end Tangent

end ThreeCubesResearch.NX
