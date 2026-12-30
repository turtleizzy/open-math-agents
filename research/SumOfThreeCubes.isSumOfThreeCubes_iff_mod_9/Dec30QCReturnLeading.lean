import Dec30QCReturnHeight
import Dec29FXPlaneRecover

/-! A line perpendicular to a normal with three distinct coordinates has nonzero cubic leading term. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem vanish_pair (g : x^3+y^3=0) (h : l*x+m*y=0) (u : l ≠ m) : x=0 ∧ y=0 := by
  have r : x= -y := (show Odd 3 from ⟨1,rfl⟩).pow_injective (by linear_combination g)
  have z : (l-m)*y=0 := by rw [r] at h; linear_combination -h
  have y0 := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr u)
  exact ⟨by omega,y0⟩

theorem Simple.leading (h : Simple W) (d : dot W v=0) (u : v ≠ 0) : cube v ≠ 0 := by
  intro e
  have stop (a : v 0=0) (b : v 1=0) (c : v 2=0) : False := u (by
    ext i
    fin_cases i
    · exact a
    · exact b
    · exact c)
  unfold cube at e
  unfold dot at d
  by_cases a : v 0=0
  · have y := vanish_pair (by simpa [a] using e : v 1^3+v 2^3=0)
      (by simpa [a] using d) (h.ne 1 2 (by decide))
    exact stop a y.1 y.2
  by_cases b : v 1=0
  · have y := vanish_pair (by simpa [b] using e : v 0^3+v 2^3=0)
      (by simpa [b] using d) (h.ne 0 2 (by decide))
    exact stop y.1 b y.2
  by_cases c : v 2=0
  · have y := vanish_pair (by simpa [c] using e : v 0^3+v 1^3=0)
      (by simpa [c] using d) (h.ne 0 1 (by decide))
    exact stop y.1 y.2 c
  exact nonzero_cubes a b c e

#print axioms Simple.leading

end
end Return

end ThreeCubesResearch.QC
