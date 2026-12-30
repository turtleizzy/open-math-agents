import Dec30QCComponent

/-! The rational quintic family above a hyperelliptic equation. -/
namespace ThreeCubesResearch.QC

namespace Family

open AGI.Quintic
variable {R : Type*} [CommRing R]

set_option maxHeartbeats 1400000

theorem norm_rows (a b c d e f r z w t : R) :
    W1 (2*b+a*t) (b+r*t) (c+2*r*t) (w*d*t) (w*(e+z*t)) (w*f) t -
      W0 (2*b+a*t) (b+r*t) (c+2*r*t) (w*d*t) (w*(e+z*t)) (w*f) t =
    t * wFirst a b c d e f r (w^2) +
      t^2 * wSecond a b c d f r z (w^2) := by
  unfold W1 W0 wFirst wSecond
  ring

theorem imaginary_rows (a b c d e f r z w t : R) :
    T (2*b+a*t) (b+r*t) (c+2*r*t) (w*d*t) (w*(e+z*t)) (w*f) t =
    w * (t * jFirst b c d e f (w^2) +
      t^2 * jSecond a b c d e f r z (w^2) +
      t^3 * jThird a b c d e f r z (w^2) +
      t^4 * jFourth a d f r z (w^2)) := by
  unfold T jFirst jSecond jThird jFourth
  ring

def applyChart (op : R → R → R → R → R → R → R → R) (m x w t : R) :=
  op (2*seedB m x + headA m x*t) (seedB m x + scale m x*t)
    (seedC m x + 2*scale m x*t) (w*headD m x*t)
    (w*(seedE m x + headV m x*t)) (w*fixF m x) t

def height (m y w : R) := w*y*coreU m (y^3)

theorem norm_vanish (m x w t : R) (hs : w^2 = branch m x) :
    applyChart W1 m x w t = applyChart W0 m x w t := by
  apply sub_eq_zero.mp
  unfold applyChart
  rw [norm_rows, hs, wFirst_eval, wSecond_eval]
  ring

theorem imaginary_eval (m y w t : R) (hs : w^2 = branch m (y^3)) :
    applyChart T m (y^3) w t = 4 * height m y w ^ 3 * t * (1-t) := by
  unfold applyChart height
  rw [imaginary_rows, hs, jFirst_eval, jSecond_eval, jThird_eval, jFourth_eval, ← hs]
  ring

def left (m y w t : R) := 9*applyChart T m (y^3) w t + applyChart P m (y^3) w t
def right (m y w t : R) := 9*applyChart T m (y^3) w t - applyChart P m (y^3) w t
def lPoly (m y w t : R) := applyChart W0 m (y^3) w t - t*applyChart W2 m (y^3) w t
def mPoly (m y w t : R) := applyChart W2 m (y^3) w t - applyChart W0 m (y^3) w t
def third (m y w t : R) := -6*height m y w*t*mPoly m y w t
def den (m y w t : R) := 6*height m y w*lPoly m y w t

theorem polynomial (m y w t : R) (hs : w^2 = branch m (y^3)) :
    left m y w t ^ 3 + right m y w t ^ 3 + third m y w t ^ 3 = t * den m y w t ^ 3 := by
  apply chord _ _ _ _ _ _ (imaginary_eval m y w t hs)
  unfold lPoly mPoly
  rw [factor, ← norm_vanish m (y^3) w t hs]
  have hn : N (applyChart W0 m (y^3) w t) (applyChart W1 m (y^3) w t)
      (applyChart W2 m (y^3) w t) t =
      applyChart P m (y^3) w t ^ 2 + 27 * applyChart T m (y^3) w t ^ 2 :=
    AGI.Quintic.norm _ _ _ _ _ _ _
  rw [norm_vanish m (y^3) w t hs] at hn
  rw [norm_vanish m (y^3) w t hs, hn]

#print axioms norm_vanish
#print axioms imaginary_eval
#print axioms polynomial

end Family

end ThreeCubesResearch.QC
