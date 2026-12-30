import Dec30QCEmbed
import Dec30QCWidth

/-! The width-27 section is an explicit point off the original parameter line. -/
namespace ThreeCubesResearch.QC

namespace Width

open Family AGI.Quintic

def markY : ℚ := -2/5
def markM : ℚ := -91/125
def markW : ℚ := 22134/78125
def kappa : ℚ := 2636984/59604644775390625
def scalar : ℚ := kappa^3 * 216

theorem new_mark : markW ^ 2 = branch markM (markY ^ 3) ∧
    markM ≠ oldM (markY ^ 3) ∧ scalar ≠ 0 := by
  unfold markW markY markM branch lin four oldM scalar kappa
  norm_num

theorem marked_input (t : ℚ) :
    Matches markM markY markW t kappa
      (2*278700297 + (-78689959)*t)
      (278700297 + 300763*t)
      (-267467541 + 2*300763*t)
      ((-23321025)*t)
      (280769025 + (-5723475)*t)
      220331475 24690120 := by
  unfold Matches
  dsimp only
  unfold height coreU markM markW markY kappa seedB seedC seedE headA headD headV
    fixF scale lin quad four
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem marked_values (k : ℤ) :
    left markM markY markW (3*k) = scalar * x k ∧
    right markM markY markW (3*k) = scalar * y k ∧
    third markM markY markW (3*k) = scalar * z k ∧
    den markM markY markW (3*k) = scalar * q k := by
  obtain ⟨ha,hb,hc,hd⟩ := match_all (marked_input (3*k))
  rw [ha,hb,hc,hd]
  unfold T P W0 W2 scalar x y z q
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

#print axioms new_mark
#print axioms marked_values

end Width

end ThreeCubesResearch.QC
