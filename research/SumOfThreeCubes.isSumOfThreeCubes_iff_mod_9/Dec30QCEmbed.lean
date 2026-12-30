import Dec30QCFamily
import Mathlib.Data.Rat.Lemmas

/-! The original quintic is the line 2m + x + 2 = 0 in the new family. -/
namespace ThreeCubesResearch.QC

namespace Family

open AGI.Quintic

variable {R : Type*} [CommRing R]

def Matches (m y w t q a b c d e f h : R) : Prop :=
  let x := y^3
  2*seedB m x + headA m x*t = q*a ∧
  seedB m x + scale m x*t = q*b ∧
  seedC m x + 2*scale m x*t = q*c ∧
  w*headD m x*t = q*d ∧
  w*(seedE m x + headV m x*t) = q*e ∧
  w*fixF m x = q*f ∧
  height m y w = q*h

theorem match_all {m y w t q a b c d e f h : R}
    (hi : Matches m y w t q a b c d e f h) :
    left m y w t = q^3*(9*T a b c d e f t + P a b c d e f t) ∧
    right m y w t = q^3*(9*T a b c d e f t - P a b c d e f t) ∧
    third m y w t = q^3*(-6*h*t*(W2 a b c d e f t - W0 a b c d e f t)) ∧
    den m y w t = q^3*(6*h*(W0 a b c d e f t - t*W2 a b c d e f t)) := by
  obtain ⟨ha,hb,hc,hd,he,hf,hh⟩ := hi
  unfold left right third den mPoly lPoly applyChart
  rw [ha,hb,hc,hd,he,hf,hh]
  unfold T P W2 W0
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

def oldM (x : ℚ) := -(x+2)/2
def oldW (x : ℚ) := 9*x*(x+2)/4
def oldScale (x : ℚ) := -x^2*(x+2)^2/64

theorem old_square (x : ℚ) : oldW x ^ 2 = branch (oldM x) x := by
  unfold branch lin four oldM oldW
  ring

theorem old_match (y t : ℚ) :
    Matches (oldM (y^3)) y (oldW (y^3)) t (oldScale (y^3))
      (A (y^3) t) (B (y^3) t) (C (y^3) t) (D (y^3) t)
      (E (y^3) t) (G (y^3) t) (H y) := by
  unfold Matches
  dsimp only
  unfold height coreU oldScale oldM oldW seedB seedC seedE headA headD headV
    fixF scale lin quad four A B C D E G H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem includes_original (y t : ℚ) :
    let m := oldM (y^3)
    let w := oldW (y^3)
    let s := oldScale (y^3)
    left m y w t = s^3 * X y t ∧ right m y w t = s^3 * Y y t ∧
    third m y w t = s^3 * Z y t ∧ den m y w t = s^3 * Q y t :=
  match_all (old_match y t)

#print axioms match_all
#print axioms old_square
#print axioms includes_original

end Family

end ThreeCubesResearch.QC
