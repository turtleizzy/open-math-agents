import Dec30QCRimCenter

/-! Two transferred linear observations coincide projectively if one recovers a center and the other lies in its size range. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem Center.tangent (e : Center n t r h W X A D) (b : dot W Y=t) :
    polar (A-D • Y) A=0 := by
  apply (mul_eq_zero.mp (show t*dot (A-D • Y) (Grad A)=0 from ?_)).resolve_left e.tn
  rw [← MeshContact.dot_scale,← e.grad,MeshContact.dot_scale,swap_dot,
    swap_dot W,MeshContact.dot_sub,swap_dot A,swap_dot (D • Y),MeshContact.dot_scale,e.plane,b]
  ring

theorem Center.parallel (e : Center n t r h W X A D) (nn : n ≠ 0)
    (d : cross (Grad A) v=0) : cross W v=0 := by
  have z : (n*D^2) • cross W v=0 := by
    rw [← cross_smul,e.grad,cross_smul,d,smul_zero]
  exact (smul_eq_zero.mp z).resolve_left (mul_ne_zero nn (pow_ne_zero _ e.lift.nz))

theorem Center.overlap (e : Center n t r h W X A D) (nc : ∀ z : ℤ, z^3 ≠ n)
    (b : dot W Y=t) (c : (q:ℤ) ∣ cube Y-n) (l : Seven.parallel q v Y)
    (mv : Box 2 i v) (mt : Fit 2 k (dot v Y))
    (u : (r:ℤ) ∣ dot v X-dot v Y)
    (hr : 2^s ≤ r) (hq : 2^j ≤ q)
    (m : max (i+h+2) (h+k)+1 < s) (z : 39*h+27+3*i < j) : cross W v=0 := by
  have nn : n ≠ 0 := fun x => nc 0 (by simp [x])
  have a := e.lift.linear mv mt u m hr
  have g : dot (A-D • Y) v=0 := by
    rw [← as_dot,charge,a,sub_self]
  exact e.parallel nn (force e.level (e.tangent b) c g l nc e.lift.nz e.lift.fa e.lift.fd mv hq z)

#print axioms Center.tangent
#print axioms Center.overlap
end
end Rim

end ThreeCubesResearch.QC
