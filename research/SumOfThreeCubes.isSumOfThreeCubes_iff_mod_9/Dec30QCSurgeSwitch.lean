import Dec30QCSurgeRoute

/-! The first terminal direction with the improved run retains both exact affine charges. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}
theorem Route.switch (e : Route n T p b a I r q W V)
    (x : Dust T p b a I j U) (y : Dust T p b a I (j+1) Y) (k : cross U Y ≠ 0) :
    On T r q W V (atDepth T p (j+1)) := by
  have f := Local.freeze x.thin (e.guard _ x.low')
  unfold atDepth at f
  have z (c : ℕ) (v : Vec) (l : Patch.Wave T b c v) :
      dot v (atDepth T p (j+1))=dot v (T c) := by
    obtain ⟨d,t⟩ := e.flat x.wave y.wave l
    rw [← f] at t
    exact center_unique k d t
  exact ⟨z _ _ e.left,z _ _ e.right⟩

theorem Route.complete (e : Route n T p b a I r q W V)
    (x : Dust T p b a I j U) (y : dot W P=E*dot W (T r)) (t : dot U P=E*dot U (atDepth T p j)) :
    dot V P=E*dot V (T q) := by
  obtain ⟨d,h⟩ := e.flat e.left x.wave e.right
  exact scaled d h (e.apart _ _ x.low x.high x.thin) y t

theorem Route.entry (e : Route n T p b a I r q W V) :
    ∃ j U Y, Dust T p b a I j U ∧ Dust T p b a I (limit I a) Y ∧
      cross U Y=0 ∧ Entry T p a I r q j W V := by
  classical
  obtain ⟨Y,y⟩ := e.dust (by unfold start limit;omega : start I a ≤ limit I a) le_rfl
  have s : ∃ j U, Dust T p b a I j U ∧ cross U Y=0 := ⟨_,Y,y,diag Y⟩
  let j := Nat.find s
  obtain ⟨U,x,k⟩ := Nat.find_spec s
  refine ⟨j,U,Y,x,y,k,?_⟩
  by_cases h : j=start I a
  · exact Or.inl h
  have l : start I a ≤ j := x.low
  have t : j ≤ limit I a := x.high
  obtain ⟨Z,d⟩ := e.dust (by omega : start I a ≤ j-1) (by omega)
  have z : cross Z U ≠ 0 := by
    intro v
    exact Nat.find_min s (by change j-1 < j;omega) ⟨Z,d,along x.thin.nz v k⟩
  have u : Dust T p b a I (j-1+1) U := by rw [show j-1+1=j by omega];exact x
  have w := e.switch d u z
  rw [show j-1+1=j by omega] at w
  exact Or.inr w

theorem Route.contact (e : Route n T p b a I r q W V)
    (z : Entry T p a I r q j W V) (l : start I a ≤ j) (y : 2*j ≤ i) :
    dot W (atDepth T p i) ≡ dot W (T r) [ZMOD (p:ℤ)^(cutAt I a j)] := by
  have k := (cutAt_size l e.pos).1
  apply ((deeper e.row e.prime (k.trans y)).dot W).trans
  by_cases h : j=start I a
  · simpa only [cutAt,h,if_true] using e.congr
  rw [cutAt,if_neg h,(z.resolve_left h).1]

theorem Route.plane (e : Route n T p b a I r q W V)
    (z : Entry T p a I r q j W V) (l : start I a ≤ j) (y : 2*j ≤ i)
    (u : Local.Point n t N P E) (v : Box p (size I a j) N)
    (g : Raw p (1500*j) h (atDepth T p i) P E) :
    dot W P=E*dot W (T r) := by
  obtain ⟨d,m,k⟩ := cutAt_size l e.pos
  obtain ⟨x,w⟩ := u.height e.level v k
  have c := (g.near.down (by omega : cutAt I a j ≤ 1500*j)).dot W
  rw [MeshContact.dot_scale] at c
  apply sub_eq_zero.mp
  apply ((e.first.dot x).sub (w.mul e.t)).cut (by omega : _ < cutAt I a j)
  exact (c.trans ((e.contact z l y).mul_left E)).symm.dvd


#print axioms Route.switch
#print axioms Route.complete
#print axioms Route.entry
#print axioms Route.plane
end
end Surge

end ThreeCubesResearch.QC
