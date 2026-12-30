import Dec30QCReturnCharge

/-! Insert the last tracked multiple and force a second direction before the fourth multiple of its depth. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

variable {B C : ℕ → Vec}

structure Joint (n : ℤ) (T : ℕ → Vec) (p a b i : ℕ) (B C : ℕ → Vec) (W : Vec) : Prop where
  stop : Stop n T p a b B W
  turn : Turn n T p b i C
  first : C b=n • W

theorem Stop.fresh (s : Stop n T p a b B W) (r : Run n T p b C) :
    cross W (C (3*b+3)) ≠ 0 := by
  intro x
  have y := r.good
  exact s.lost ((r.short _ (by omega : b ≤ 3*b+3)).follow y.window.row y.prime
    (flip_cross x) (by omega))

theorem Stop.joint (s : Stop n T p a b B W) : ∃ i C, Joint n T p a b i B C W := by
  have d := s.deep
  have r := s.run.after (by omega : a ≤ b)
  let C := Function.update B b (n • W)
  have h : C b=n • W := Function.update_self _ _ _
  have g : Run n T p b C := by
    refine ⟨r.free,r.guard,fun j l => ?_⟩
    by_cases u : j=b
    · rw [u,h]
      exact s.core.thin s.run.good r.good (by omega) s.last
    · unfold C
      rw [Function.update_of_ne u]
      exact r.short j l
  have t : cross (C b) (C (3*b+3)) ≠ 0 := by
    rw [h,cross_smul]
    exact smul_ne_zero r.good.nn (s.fresh g)
  obtain ⟨i,y⟩ := g.turn t
  exact ⟨i,C,s,y,h⟩

theorem Joint.ann (e : Joint n T p a b i B C W) :
    dot (cross W (C (3*b+3))) (C (i+1))=0 := by
  have y := e.turn.lo
  have h := e.turn.hi
  have g := e.turn.run
  have k := g.good.huge
  have d := (g.good.flat (g.up le_rfl (by omega))
    (g.up (by omega : b ≤ 3*b+3) (by omega))
    (g.up (by omega : b ≤ i+1) (by omega))).1
  rw [e.first,det,cross_smul,swap_dot,MeshContact.dot_scale,swap_dot] at d
  exact (mul_eq_zero.mp d).resolve_left g.good.nn

#print axioms Stop.joint
#print axioms Joint.ann
end
end Return

end ThreeCubesResearch.QC
