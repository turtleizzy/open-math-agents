import Dec30QCReturnTouch

/-! An earlier change is followed by one long primitive normal interval. Its recovered numerator is small enough to enforce the previous plane. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem touch_early {j : ℕ} (s : Slope n x p i (4*j) N U)
    (g : 2000*j ≤ i) (r : 100*a+100 ≤ b) (l : b < j)
    (w : Box p a W) (t0 : Fit p (4*a) t) (k : Fit p a n) (y : Box p j N)
    (z : dot W U ≡ t [ZMOD (p:ℤ)^j]) (e : dot N v=0) :
    ∃ P E, Touch n t p b W v U P E := by
  obtain ⟨P,E,h,u⟩ := s.recover (by omega) (by omega : 60*(4*j)+1500*j ≤ i) (by omega)
  obtain ⟨a0,d0⟩ := h.height k y (by omega : a+j ≤ (3*j/4)*2)
  refine ⟨P,E,h.dn,u.unit h.red (by omega),h.level,?_,h.normal v e,u.near.down (by omega)⟩
  have c := (u.near.down (by omega : j ≤ 1500*j)).dot W
  rw [MeshContact.dot_scale] at c
  apply sub_eq_zero.mp
  apply ((w.dot a0).sub (d0.mul t0)).cut (by omega : _ < j)
  exact (c.trans (z.mul_left _)).symm.dvd

#print axioms touch_early

end
end Return

end ThreeCubesResearch.QC
