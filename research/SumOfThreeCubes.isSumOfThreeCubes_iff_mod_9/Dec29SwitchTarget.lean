import Dec29SwitchIntegral
import Dec29RootBarrierTarget

/-! Equivalent forms of the original signed theorem using the improved fixed-center bound. -/
namespace ThreeCubesResearch.Switch

open Stride FX.Mesh DyadicCount XS SumOfThreeCubes RootBarrier

theorem below_iff (n : ℤ) {a b : ℕ} (r : 500*a<193*b) :
    AtRate n a b ↔ IsSumOfThreeCubes n := by
  constructor
  · rintro ⟨T,row,⟨D,A,E,d,e,c⟩,s⟩
    obtain ⟨x,y,z,u⟩ := recover (of_progression row e c) d s r
    exact ⟨x,y,z,u.symm⟩
  · rintro ⟨x,y,z,u⟩
    exact attained ⟨x,y,z,u.symm⟩ _ _

theorem sharpen_iff {a b : ℕ} (r : 500*a<193*b) :
    (type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9) ↔
    (∀ n : ℤ, AtRate n 1 2 → AtRate n a b) := by
  constructor
  · exact fun h n g => (below_iff n r).mpr ((h n).mpr ((upper_iff n).mp g))
  · intro h n
    exact ⟨mod_9_of_isSumOfThreeCubes n,fun g =>
      (below_iff n r).mp (h n ((upper_iff n).mpr g))⟩

theorem variable_iff :
    (type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9) ↔
    ∀ n : ℤ, AtRate n 1 2 → ∃ a b : ℕ, 500*a<193*b ∧ AtRate n a b := by
  constructor
  · exact fun h n g => ⟨0,1,by decide,(sharpen_iff (by decide : 500*0<193*1)).mp h n g⟩
  · intro h n
    refine ⟨mod_9_of_isSumOfThreeCubes n,fun g => ?_⟩
    obtain ⟨a,b,r,s⟩ := h n ((upper_iff n).mpr g)
    exact (below_iff n r).mp s

#print axioms below_iff
#print axioms sharpen_iff
#print axioms variable_iff

end ThreeCubesResearch.Switch
