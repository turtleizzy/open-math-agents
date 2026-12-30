import Dec30QCLeapContact

/-! A long terminal direction in the prime family gives the tangency from its primitive normal. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem support (x : cross U N=0) (nz : U ≠ 0) (unit : ∃ R, dot R N=1)
    (p : Local.Point n (dot N X) N P E) (d : dot V U=0) :
    dot U P=E*dot U X ∧ polar V P=0 := by
  obtain ⟨R,y⟩ := unit
  have e := MeshContact.primitive_multiple y x
  have z : dot R U ≠ 0 := fun u => nz (e.trans (by rw [u,zero_smul]))
  rw [e,MeshContact.dot_scale] at d
  refine ⟨?_,p.normal _ (by rw [swap_dot];exact (mul_eq_zero.mp d).resolve_left z)⟩
  rw [e,swap_dot,swap_dot _ X,MeshContact.dot_scale,MeshContact.dot_scale,
    swap_dot P,swap_dot X,p.plane]
  ring

theorem Axis.early (e : Axis n T p b a I r q W V) (l : j ≤ middle I a)
    (x : Dust T p b a I j U) (y : Dust T p b a I (limit I a) Y)
    (h : cross U Y=0) (z : Entry T p a I r q j W V) :
    Tangency n (dot W (T r)) (dot V (T q)) W V := by
  have ap := e.pos
  have g := e.guard _ x.low'
  have s : 2000*j ≤ limit I a/3 := by unfold middle at l;unfold limit;omega
  have jp := x.thin.pos
  obtain ⟨N,c,u⟩ := x.thin.core
  have f := y.thin.follow e.row e.prime (along x.thin.nz (flip_cross h) u) s
  have k := Local.guide c g (by omega : j ≤ 2000*j) f
  obtain ⟨P,E,r0,w⟩ := k.recover (by omega) (by omega : 60*(4*j)+1500*j ≤ 2000*j) (by omega)
  have v : Box p (size I a j) N := by
    obtain ⟨R,t⟩ := c.unit
    have d := MeshContact.primitive_multiple t u
    exact x.small.cancel d (fun z => x.thin.nz (d.trans (by rw [z,zero_smul])))
  have b0 := e.plane z x.low (by omega : 2*j ≤ 2000*j) r0 v w
  obtain ⟨u0,u1⟩ := support u x.thin.nz c.unit r0 (e.flat e.left e.right x.wave).1
  exact ⟨P,E,r0.dn,r0.level,b0,e.complete x b0 u0,u1⟩

theorem Axis.tangent (e : Axis n T p b a I r q W V) :
    Tangency n (dot W (T r)) (dot V (T q)) W V := by
  obtain ⟨j,U,Y,x,y,h,z⟩ := e.entry
  by_cases l : j ≤ middle I a
  · exact e.early l x y h z
  have t : j ≠ start I a := by unfold middle at l;unfold start;omega
  exact e.late (by omega : middle I a ≤ j) x.high (z.resolve_left t)

#print axioms support
#print axioms Axis.early
#print axioms Axis.tangent
end
end Leap

end ThreeCubesResearch.QC
