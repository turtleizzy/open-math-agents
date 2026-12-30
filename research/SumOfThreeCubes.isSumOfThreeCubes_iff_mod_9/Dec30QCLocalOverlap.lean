import Dec30QCLocalSwitch

/-! At the last depth of the long tracking interval a new normal preserves all zero coordinates. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

variable {B C : ℕ → Vec}

structure Overlap (n : ℤ) (T : ℕ → Vec) (p a b i : ℕ) (B C : ℕ → Vec) (W : Vec) : Prop where
  stop : Boundary n T p a b B W
  turn : Switch n T p b i C
  first : C b=n • W

theorem Boundary.fresh (s : Boundary n T p a b B W) (r : Walk n T p b C) :
    cross W (C (3*b+3)) ≠ 0 := by
  intro x
  have y := r.good
  exact s.lost ((r.short _ (by omega : b ≤ 3*b+3)).follow y.window.row y.prime
    (flip_cross x) (by omega))

theorem Boundary.joint (s : Boundary n T p a b B W) : ∃ i C, Overlap n T p a b i B C W := by
  have d := s.deep
  have r := s.run.after (by omega : a ≤ b)
  let C := Function.update B b (n • W)
  have h : C b=n • W := Function.update_self _ _ _
  have g : Walk n T p b C := by
    refine ⟨r.free,r.guard,fun j l => ?_,?_⟩
    · by_cases u : j=b
      · rw [u,h]
        exact advance s.core s.run.good r.good (by omega) s.last
      · unfold C
        rw [Function.update_of_ne u]
        exact r.short j l
    · apply s.run.within.imp_right
      rintro ⟨L,nz,v⟩
      refine ⟨L,nz,fun j l => ?_⟩
      by_cases u : j=b
      · have z := MeshContact.cross_nested (B a) W L
        rw [s.direct,show cross 0 L=0 by ext i;fin_cases i <;> simp [cross],
          swap_dot (B a),v _ le_rfl,zero_smul,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at z
        rw [u,h,MeshContact.dot_scale,swap_dot,(smul_eq_zero.mp z).resolve_right
          s.run.start.nz,mul_zero]
      · unfold C
        rw [Function.update_of_ne u]
        exact v j (by omega)
  have t : cross (C b) (C (3*b+3)) ≠ 0 := by
    rw [h,cross_smul]
    exact smul_ne_zero r.good.nn (s.fresh g)
  obtain ⟨i,y⟩ := g.switch ⟨3*b+3,by omega,by have := r.good.huge;omega,t⟩
  exact ⟨i,C,s,y,h⟩

theorem Overlap.ann (e : Overlap n T p a b i B C W) :
    dot (cross W (C (3*b+3))) (C (i+1))=0 := by
  have y := e.turn.lo
  have h := e.turn.hi
  have g := e.turn.run
  have k := g.good.huge
  have d := (g.flat le_rfl (by omega)
    (by omega : b ≤ 3*b+3) (by omega)
    (by omega : b ≤ i+1) (by omega)).1
  rw [e.first,det,cross_smul,swap_dot,MeshContact.dot_scale,swap_dot] at d
  exact (mul_eq_zero.mp d).resolve_left g.good.nn

#print axioms Boundary.joint
#print axioms Overlap.ann

theorem Overlap.box (e : Overlap n T p a b i B C W) : Box p (2*b+2) (C (3*b+3)) :=
  ((e.turn.run.short _ (by omega : b ≤ 3*b+3)).box e.turn.run.good.prime).mono (by omega)

theorem Overlap.old (e : Overlap n T p a b i B C W) :
    dot W (atDepth T p (i+1))=dot W (atDepth T p a) := by
  have g := e.stop.run.good
  have h := e.stop.deep
  have t := e.turn.charge le_rfl (by omega)
  rw [e.first,swap_dot,swap_dot _ (atDepth T p b),MeshContact.dot_scale,
    MeshContact.dot_scale] at t
  rw [swap_dot, mul_left_cancel₀ g.nn t, swap_dot]
  exact (guide e.stop.core g (by omega) e.stop.last).plane

theorem Overlap.new (e : Overlap n T p a b i B C W) :
    Fit p (10*b) (dot (C (3*b+3)) (atDepth T p (i+1))) := by
  have g := e.turn.run.good
  have h := g.huge
  have d : b ≤ 3*b+3 := by omega
  rw [e.turn.charge d (by omega)]
  exact (e.box.dot (g.box d)).mono (by omega)

theorem Overlap.clash (e : Overlap n T p a b i B C W)
    (u : Touch n (dot W (atDepth T p a)) p b W (cross W (C (3*b+3))) (atDepth T p (b+1)) P E) :
    False := by
  have g := e.stop.run.good
  have d := e.stop.deep
  have s := guide e.stop.core g (by omega) e.stop.last
  have y := (e.turn.run.short _ (by omega : b ≤ 3*b+3)).ly g.window.row g.prime
    (by omega : b ≤ 3*b+3)
  exact Local.clash g.window.nc g.window.hp d s e.stop.lost
    (deeper g.window.row g.prime (by omega)) u (e.stop.last.div e.stop.core.unit.choose_spec y)
    (by
      refine ⟨_,rfl,fun j z => ?_⟩
      have h := e.turn.run.good
      have x := h.zero e.stop.core.unit.choose_spec e.stop.last j z
      exact short_zero (e.turn.run.short _ (by omega)) h.prime (by omega) j x)
    (vanishing _ _) (e.stop.fresh e.turn.run)
    (((e.stop.core.box g.prime).cross e.box).mono (by omega))

#print axioms Overlap.new
#print axioms Overlap.clash
end
end Local

end ThreeCubesResearch.QC
