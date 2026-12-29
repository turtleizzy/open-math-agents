import Dec29RootBarrierUpper
import Dec29DyadicCountTarget

/-! An exact exponent-improvement criterion for the original signed conjecture. -/
namespace ThreeCubesResearch.RootBarrier

open Stride FX.Mesh DyadicCount XS SumOfThreeCubes

theorem upper_iff (n : ℤ) :
    AtRate n 1 2 ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
  constructor
  · rintro ⟨T,row,_⟩
    exact Tri.admissible_of_level (x:=T 3 0) (y:=T 3 1) (z:=T 3 2)
      (by simpa only [Nat.cast_ofNat,show (3:ℤ)^2=9 by decide,cube] using row.precise 3 (by decide))
  intro ok
  by_cases z : n=0
  · exact attained ⟨0,0,0,by simp [z]⟩ _ _
  obtain ⟨D,A,C,T,g,_,f⟩ := QuadLift.universal z ok 1 Nat.one_pos
  exact ⟨T,⟨f.compatible,f.accurate⟩,on_progression f g,three_halves f⟩

theorem rate_iff (n : ℤ) {a b : ℕ} (r : 2*a*(a+b)< b^2) :
    AtRate n a b ↔ IsSumOfThreeCubes n := by
  constructor
  · rintro ⟨T,row,⟨D,A,E,d,e,c⟩,s⟩
    obtain ⟨x,y,z,u⟩ := (of_progression row e c).recover d s r
    exact ⟨x,y,z,u.symm⟩
  · rintro ⟨x,y,z,u⟩
    exact attained ⟨x,y,z,u.symm⟩ _ _

theorem target_iff {a b : ℕ} (r : 2*a*(a+b)< b^2) :
    (type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9) ↔
    (∀ n : ℤ, AtRate n 1 2 → AtRate n a b) := by
  constructor
  · exact fun h n g => (rate_iff n r).mpr ((h n).mpr ((upper_iff n).mp g))
  · intro h n
    exact ⟨mod_9_of_isSumOfThreeCubes n,fun g =>
      (rate_iff n r).mp (h n ((upper_iff n).mpr g))⟩

#print axioms upper_iff
#print axioms rate_iff
#print axioms target_iff

end ThreeCubesResearch.RootBarrier
