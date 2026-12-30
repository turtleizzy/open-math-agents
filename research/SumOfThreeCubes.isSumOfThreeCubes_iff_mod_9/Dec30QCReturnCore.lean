import Dec30QCReturnEcho

/-! A primitive short direction determines a slope once tracking persists beyond the initial index. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Core (T : ℕ → Vec) (p a : ℕ) (W : Vec) : Prop where
  unit : ∃ R, dot R W=1
  size : ∃ v, Thin T p a v ∧ sz W ≤ sz v

theorem Thin.core (e : Thin T p a v) : ∃ W, Core T p a W ∧ cross v W=0 := by
  obtain ⟨x,W,R,y,z,g⟩ := MeshSharp.primitive e.nz
  have s : sz W ≤ sz v := by
    rw [z,sc_sz,abs_of_pos y]
    exact le_mul_of_one_le_left (sz_nonneg W) (by omega)
  exact ⟨W,⟨⟨R,g⟩,v,e,s⟩,by rw [z,cross_smul,diag,smul_zero]⟩

theorem Core.nz (e : Core T p a W) : W ≠ 0 := MeshContact.dot_ne e.unit.choose_spec

theorem Core.box (e : Core T p a W) (hp : p.Prime) : Box p a W := by
  obtain ⟨v,y,z⟩ := e.size
  exact Box.of_size hp (z.trans ((y.box hp).mono (by omega)).size)

theorem Core.slope (e : Core T p a W) (g : Good n T p a) (s : a ≤ j)
    (h : Track p j W (atDepth T p j)) :
    Slope n (dot W (atDepth T p a)) p j (4*a) W (atDepth T p j) := by
  have w := e.box g.prime
  have h1 := g.huge
  have y := h.transfer (deeper g.window.row g.prime s).symm s
  obtain ⟨v,x,k⟩ := e.size
  have m := x.hold g s k h
  have d := level g.window.row g.prime j
  exact ⟨g.nn,g.fn.mono (by omega),(w.dot (g.box le_rfl)).mono (by omega),w.mono (by omega),
    g.simple _ _ e.unit.choose_spec y,e.unit,d,m,by rw [← m];exact h.match_grad d⟩

theorem Core.thin (e : Core T p a W) (g : Good n T p a) (u : Good n T p b)
    (s : 6*a ≤ b) (h : Track p b W (atDepth T p b)) : Thin T p b (n • W) :=
  u.shrink (smul_ne_zero g.nn e.nz) ((e.box g.prime).scale g.fn) (by omega)
    (h.parallel (level g.window.row g.prime b))

#print axioms Thin.core
#print axioms Core.slope
#print axioms Core.thin
end
end Return

end ThreeCubesResearch.QC
