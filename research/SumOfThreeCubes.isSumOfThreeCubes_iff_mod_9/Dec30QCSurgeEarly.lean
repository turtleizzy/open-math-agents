import Dec30QCSurgeLate

/-! Bounds for the recovered rational tangent in the absence of a late change. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}
theorem Route.early (e : Route n T p b a I r q W V) (top : p^(limit I a) ≤ 2^h) (l : j ≤ middle I a)
    (x : Dust T p b a I j U) (y : Dust T p b a I (limit I a) Y)
    (hh : cross U Y=0) (z : Entry T p a I r q j W V) :
    Touch n (dot W (T r)) (dot V (T q)) W V h := by
  have ap := e.pos
  have g := e.guard _ x.low'
  have s : 2000*j ≤ limit I a/3 := by unfold middle at l;unfold limit;omega
  have jp := x.thin.pos
  obtain ⟨N,c,u⟩ := x.thin.core
  have f := y.thin.follow e.row e.prime (along x.thin.nz (flip_cross hh) u) s
  have k := Local.guide c g (by omega : j ≤ 2000*j) f
  obtain ⟨P,E,r0,w⟩ := k.recover (by omega) (by omega : 60*(4*j)+1500*j ≤ 2000*j) (by omega)
  have v : Box p (size I a j) N := by
    obtain ⟨R,t⟩ := c.unit
    have d := MeshContact.primitive_multiple t u
    exact x.small.cancel d (fun z => x.thin.nz (d.trans (by rw [z,zero_smul])))
  have b0 := e.plane z x.low (by omega : 2*j ≤ 2000*j) r0 v w
  obtain ⟨u0,u1⟩ := support u x.thin.nz c.unit r0 (e.flat e.left e.right x.wave).1
  exact ⟨P,E,r0.dn,r0.level,b0,e.complete x b0 u0,u1,
    fun i => fit_into (w.fa i) top (by unfold limit;unfold middle at l;omega),
    fit_into w.fd top (by unfold limit;unfold middle at l;omega)⟩

theorem Route.tangent (e : Route n T p b a I r q W V) (top : p^(limit I a) ≤ 2^h) :
    Touch n (dot W (T r)) (dot V (T q)) W V h := by
  obtain ⟨j,U,Y,x,y,h,z⟩ := e.entry
  by_cases l : j ≤ middle I a
  · exact e.early top l x y h z
  have t : j ≠ start I a := by unfold middle at l;unfold start;omega
  exact e.late top (by omega : middle I a ≤ j) x.high (z.resolve_left t)


#print axioms Route.early
#print axioms Route.tangent
end
end Surge

end ThreeCubesResearch.QC
