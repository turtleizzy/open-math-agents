import Dec30QCReturnJoint

/-! Estimate the two affine charges and projective normal at the direction change. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

variable {B C : ℕ → Vec}

theorem Thin.ly (v0 : Thin T p j v) (row : Row n T) (hp : p.Prime) (s : b ≤ j) :
    Seven.parallel (p^b) v (atDepth T p b) := by
  obtain ⟨x,h⟩ := v0.line
  have m : Near p j v (x • Grad (atDepth T p j)) :=
    Near.of_dvd (fun k => by rw [← Nat.cast_pow]; exact h k)
  have c := (m.down s).trans ((deeper row hp s).grad.scale x)
  exact ⟨x,fun k => by rw [Nat.cast_pow]; exact c.dvd k⟩

theorem Joint.box (e : Joint n T p a b i B C W) : Box p (2*b+2) (C (3*b+3)) :=
  ((e.turn.run.short _ (by omega : b ≤ 3*b+3)).box e.turn.run.good.prime).mono (by omega)

theorem Joint.old (e : Joint n T p a b i B C W) :
    dot W (atDepth T p (i+1))=dot W (atDepth T p a) := by
  have g := e.stop.run.good
  have h := e.stop.deep
  have t := e.turn.charge le_rfl (by omega)
  rw [e.first,swap_dot,swap_dot _ (atDepth T p b),MeshContact.dot_scale,
    MeshContact.dot_scale] at t
  rw [swap_dot, mul_left_cancel₀ g.nn t, swap_dot]
  exact (e.stop.core.slope g (by omega) e.stop.last).plane

theorem Joint.new (e : Joint n T p a b i B C W) :
    Fit p (10*b) (dot (C (3*b+3)) (atDepth T p (i+1))) := by
  have g := e.turn.run.good
  have h := g.huge
  have d : b ≤ 3*b+3 := by omega
  rw [e.turn.charge d (by omega)]
  exact (e.box.dot (g.box d)).mono (by omega)

theorem Joint.clash (e : Joint n T p a b i B C W)
    (u : Touch n (dot W (atDepth T p a)) p b W (cross W (C (3*b+3))) (atDepth T p (b+1)) P E) :
    False := by
  have g := e.stop.run.good
  have d := e.stop.deep
  have s := e.stop.core.slope g (by omega) e.stop.last
  have y := (e.turn.run.short _ (by omega : b ≤ 3*b+3)).ly g.window.row g.prime
    (by omega : b ≤ 3*b+3)
  exact Return.clash g.window.nc g.window.hp d s e.stop.lost
    (deeper g.window.row g.prime (by omega)) u (e.stop.last.div e.stop.core.unit.choose_spec y)
    (vanishing _ _) (e.stop.fresh e.turn.run)
    (((e.stop.core.box g.prime).cross e.box).mono (by omega))

#print axioms Joint.new
#print axioms Joint.clash
end
end Return

end ThreeCubesResearch.QC
