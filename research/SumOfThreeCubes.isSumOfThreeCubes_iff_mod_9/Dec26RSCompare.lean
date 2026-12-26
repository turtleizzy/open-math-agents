import Dec26RSRotation
import Dec26SexticValuation

/-! Pointwise separation between the binary cubic and the rotating conic.
Here the pre-rotation pair is integral. -/
namespace ThreeCubesResearch.RaySufficiency.Compare
open ThreeCubesResearch
open SexticCubic

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem from_conic :
    CubicLine.Chart 105 (-7) 8 (-4) (-26) 0 (-4) 44 13 ∧
    ¬ Aux 105 (-1) (-4) (-15) ∧ ¬ Aux 105 (-4) (-7) 12 ∧
    ¬ Aux 105 11 8 3 := by
  refine ⟨Rotation.oneHundredFive, ?_, ?_, ?_⟩
  · exact_mod_cast valuation_block (p:=7) (n:=105) (s:=-1) (z:=-4) (r:=-15)
      (by unfold Anisotropic; decide +kernel) (by decide) (by decide)
  · exact_mod_cast valuation_block (p:=5) (n:=105) (s:=-4) (z:=-7) (r:=12)
      (by unfold Anisotropic; decide +kernel) (by decide) (by decide)
  · exact_mod_cast valuation_block (p:=5) (n:=105) (s:=11) (z:=8) (r:=3)
      (by unfold Anisotropic; decide +kernel) (by decide) (by decide)

theorem from_cubic :
    Aux 3 (-2) 1 0 ∧
    ∀ (r v : ℤ) (u T p : ℚ), ¬ CubicLine.Chart 3 1 1 1 r v u T p := by
  refine ⟨⟨-1,2,by norm_num⟩, ?_⟩
  intro r v u T p h
  obtain ⟨a,b,c,rfl,rfl,rfl⟩ := h.integral
  have he : 3*b^2+4*(3-a^3)+a^4+24*a=0 := by
    have hq : 3*(b:ℚ)^2+4*(3-(a:ℚ)^3)+a^4+24*a=0 := by
      have ht := h.conic
      push_cast at ht
      linear_combination ht
    exact_mod_cast hq
  have hp : c^2=2*(3-a^3) := by
    have hq : (c:ℚ)^2=2*(3-(a:ℚ)^3) := by
      have ht := h.pair
      push_cast at ht
      linear_combination ht
    exact_mod_cast hq
  have h1 : 3*(b:ZMod 8)^2+4*(3-(a:ZMod 8)^3)+a^4+24*a=0 := by
    simpa using congrArg (fun w : ℤ => (w:ZMod 8)) he
  have h2 : (c:ZMod 8)^2=2*(3-(a:ZMod 8)^3) := by
    simpa using congrArg (fun w : ℤ => (w:ZMod 8)) hp
  have impossible : ∀ a b c : ZMod 8,
      3*b^2+4*(3-a^3)+a^4+24*a=0 → c^2=2*(3-a^3) → False := by decide +kernel
  exact impossible _ _ _ h1 h2

theorem seed {r t b : ℚ}
    (h : (36*r-b^3)^2=(-6*t)^3-18*b^2*(-6*t)+b^6-216) :
    Aux ((1+r)^3+(1-r)^3+t^3) (-2) t (2*r) := by
  refine ⟨-1,b,?_⟩
  linear_combination -h/36

#print axioms from_conic
#print axioms from_cubic
#print axioms seed

end ThreeCubesResearch.RaySufficiency.Compare
