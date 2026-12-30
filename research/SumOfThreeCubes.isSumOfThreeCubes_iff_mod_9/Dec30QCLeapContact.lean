import Dec30QCLeapEntry

/-! One affine congruence suffices to put the recovered point exactly on the first plane. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem Axis.contact (e : Axis n T p b a I r q W V)
    (z : Entry T p a I r q j W V) (l : start I a ≤ j) (y : 2*j ≤ i) :
    dot W (atDepth T p i) ≡ dot W (T r) [ZMOD (p:ℤ)^(cutAt I a j)] := by
  have k := (cutAt_size l e.pos).1
  apply ((deeper e.row e.prime (k.trans y)).dot W).trans
  by_cases h : j=start I a
  · simpa only [cutAt,h,if_true] using e.congr
  rw [cutAt,if_neg h,(z.resolve_left h).1]

theorem Axis.plane (e : Axis n T p b a I r q W V)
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

#print axioms Axis.contact
#print axioms Axis.plane
end
end Leap

end ThreeCubesResearch.QC
