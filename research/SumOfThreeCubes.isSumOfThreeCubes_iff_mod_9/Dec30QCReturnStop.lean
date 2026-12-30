import Dec30QCReturnCore

/-! The first long tracked direction has a last depth of agreement. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

variable {B : ℕ → Vec}

structure Stop (n : ℤ) (T : ℕ → Vec) (p a b : ℕ) (B : ℕ → Vec) (W : Vec) : Prop where
  run : Run n T p a B
  deep : 1000000*a ≤ b
  core : Core T p a W
  last : Track p b W (atDepth T p b)
  lost : ¬ Track p (b+1) W (atDepth T p (b+1))

theorem maximal (r : Run n T p a B) (c : Core T p a W)
    (d : Track p (1000000*a) W (atDepth T p (1000000*a))) :
    ∃ b, Stop n T p a b B W := by
  classical
  have g := r.good
  have w := (c.slope g (by omega) d).simple
  have x : cross W (axis 0) ≠ 0 := by
    intro h
    have y := cross_coord h 1 0
    exact w.nz 1 (by simpa [axis] using y)
  have h := r.free.avoid g.window.row g.prime x
  have e : ∃ j : ℕ, ¬ Track p j W (atDepth T p j) := by
    obtain ⟨j,u⟩ := h.exists
    exact ⟨j,fun h => u W _ c.unit.choose_spec h ((swap_dot _ _).trans (vanishing _ _))⟩
  let b := Nat.find e
  have y : ¬ Track p b W (atDepth T p b) := Nat.find_spec e
  have l : 1000000*a < b := by
    by_contra! q
    exact y (d.transfer (deeper g.window.row g.prime q).symm q)
  refine ⟨b-1,r,by omega,c,?_,?_⟩
  · exact not_not.mp (Nat.find_min e (by change b-1 < b;omega))
  · rw [show b-1+1=b by omega]
    exact y

theorem Run.stop (r : Run n T p a B) : ∃ j b W, a ≤ j ∧ Stop n T p j b B W := by
  obtain ⟨j,s,l⟩ := r.echo
  have f := r.after s
  obtain ⟨W,c,h⟩ := f.start.core
  have y := f.short (10000000000*j) (by omega)
  have k := y.follow f.good.window.row f.good.prime (along f.start.nz (flip_cross l) h)
    (by omega : 1000000*j ≤ 10000000000*j/3)
  obtain ⟨b,t⟩ := maximal f c k
  exact ⟨j,b,W,s,t⟩

#print axioms Run.stop
end
end Return

end ThreeCubesResearch.QC
