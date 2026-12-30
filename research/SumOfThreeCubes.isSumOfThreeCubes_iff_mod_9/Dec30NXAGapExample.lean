import Dec30NXAGapGlobal

/-! A represented example with the rational tower and the obstruction for every local pair sum supported at two, three and five. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne DGap

set_option maxHeartbeats 2000000

namespace AGap

theorem example_level :
    (-25795 : ℤ)^3+8024^3+25301^3= -450710151150 ∧
    Properties 5 (-450710151150) := by
  have h : 4*(-450710151150:ℤ)=1-1342699^2 := by norm_num
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · intro q hp i j
    have g : q=5 := by
      by_contra k
      have : q=4 := by omega
      rw [this] at hp
      norm_num at hp
    subst q
    refine ⟨4,-3605681210,by norm_num,?_⟩
    intro x v
    have a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr v
    push_cast at a
    exact (show ∀ y : ZMod 5, 4-3*y^2≠0 by decide) _ a
  · exact tower (r:=1) (t:=669) (by unfold U;norm_num) (by decide) h
  intro x y z
  exact pole (by decide) (.inr (by decide)) (by decide) h (u:=111) (v:=-5) (w:=-7)
    (by unfold NormAtTwo.form;norm_num)

#print axioms example_level

end AGap

end ThreeCubesResearch.NX
