import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact chord ratios for a pair-sum ratio of 121. -/
namespace ThreeCubesResearch.RadialSplitSummandChord

def lineFactor (w t : ℚ) : ℚ := 243*t+1353*w
def shortX (w t : ℚ) : ℚ := 9*(t-1331*w)*(t+1331*w)/(1-11^6)
def slope (w t : ℚ) : ℚ := (t+1331*w)/440
def thirdX (w t : ℚ) : ℚ := (slope w t)^2-(1+1/121)*shortX w t

theorem short_x_from_level (w t s k n : ℚ)
    (hq : 4*n=k*s^3+3*s*w^2) (hp : 4*n=k*(121*s)^3+3*s*t^2) :
    s*shortX w t=12*n := by
  unfold shortX
  linear_combination (-3/(1-11^6):ℚ)*(hp-(11^6:ℚ)*hq)

theorem chord_ratio (w t : ℚ) :
    shortX w t * lineFactor w t = thirdX w t * (-120*(t-1331*w)) := by
  unfold lineFactor shortX thirdX slope
  unfold shortX
  ring

theorem chord_difference (w t : ℚ) :
    (slope w t*(shortX w t-thirdX w t)-3*w*shortX w t) * lineFactor w t =
      3*thirdX w t*((slope w t/3-w)*(-120*(t-1331*w))-
        slope w t/3*lineFactor w t) := by
  linear_combination (slope w t - 3*w)*chord_ratio w t

theorem fixed_norm (delta a b u v : ℚ) (hab : a*b=delta*(1-11^6)) :
    a*lineFactor ((a*u^2+b*v^2)/2) ((a*u^2-b*v^2)/2) =
      798*(a^2*u^2-delta*1110^2*v^2) := by
  unfold lineFactor
  linear_combination 555*v^2*hab

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem rank_seed :
    let w : ZMod 7 := (1+(-(1-11^6)/3)*2^2)/2
    let t : ZMod 7 := (1-(-(1-11^6)/3)*2^2)/2
    let n : ZMod 7 := (2^3+3*2*w^2)/4
    let x : ZMod 7 := 12*n/2
    let y : ZMod 7 := 3*x*w
    let x' : ZMod 7 := x/121
    let y' : ZMod 7 := 3*x'*(t/11)
    n=5 ∧ -432*n^2=1 ∧ x=2 ∧ y=3 ∧ x'=1 ∧ y'=3 ∧
      (((y-y')/(x-x'))^2-x-x', ((y-y')/(x-x'))*(x-4)-y)=(4,4) := by
  decide +kernel

theorem doubles_at_seven : ∀ x y : ZMod 7, y^2=x^3+1 → y≠0 →
    (3*x^2/(2*y))^2-2*x=0 := by decide +kernel

end ThreeCubesResearch.RadialSplitSummandChord

#print axioms ThreeCubesResearch.RadialSplitSummandChord.short_x_from_level
#print axioms ThreeCubesResearch.RadialSplitSummandChord.chord_ratio
#print axioms ThreeCubesResearch.RadialSplitSummandChord.chord_difference
#print axioms ThreeCubesResearch.RadialSplitSummandChord.fixed_norm
#print axioms ThreeCubesResearch.RadialSplitSummandChord.rank_seed
#print axioms ThreeCubesResearch.RadialSplitSummandChord.doubles_at_seven
