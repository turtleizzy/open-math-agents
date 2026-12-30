import Dec30QCSwellBalanced
import Dec29FXMeshLattice

/-! Crossing pairs in the short tangent frame supplies three independent gradient directions. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem Balanced.gradients (e : Balanced S b q U) :
    frame (fun v => Track q 1 v U) ((2:ℤ)^(2*top S b+1)) := by
  obtain ⟨X,Y,Z,x,y,z,f,g,h,d⟩ := e.full
  have m (V W : Vec) (u : sz V ≤ 2^(top S b)) (v : sz W ≤ 2^(top S b)) :
      sz (cross V W) ≤ 2^(2*top S b+1) := by
    apply (cross_sz V W).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left u (by decide : (0:ℤ) ≤ 2)) v
      (sz_nonneg _) (by positivity)).trans_eq
    rw [mul_comm 2 (top S b),pow_succ',pow_mul,sq,mul_assoc]
  rw [← pow_one (q:ℤ)] at x y z
  exact ⟨cross Y Z,cross Z X,cross X Y,Local.cross_track y z,Local.cross_track z x,
    Local.cross_track x y,m Y Z g h,m Z X h f,m X Y f g,by rw [cyclic_det];exact pow_ne_zero _ d⟩

theorem Balanced.parallel (e : Balanced S b q U) (nn : n ≠ 0)
    (c : cube U ≡ n [ZMOD (q:ℤ)^1]) :
    frame (fun v => Seven.parallel q v U) (|n| * (2:ℤ)^(2*top S b+1)) := by
  obtain ⟨X,Y,Z,x,y,z,f,g,h,d⟩ := e.gradients
  have t (v : Vec) (a : Track q 1 v U) : Seven.parallel q (n • v) U := by
    simpa only [pow_one] using a.parallel c
  refine ⟨n • X,n • Y,n • Z,t X x,t Y y,t Z z,?_,?_,?_,?_⟩
  · rw [sc_sz]
    exact mul_le_mul_of_nonneg_left f (abs_nonneg _)
  · rw [sc_sz]
    exact mul_le_mul_of_nonneg_left g (abs_nonneg _)
  · rw [sc_sz]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  rw [det_scale]
  exact mul_ne_zero (pow_ne_zero _ nn) d

#print axioms Balanced.gradients
#print axioms Balanced.parallel
end
end Swell

end ThreeCubesResearch.QC
