import Dec30QCLeapDust

/-! The affine charges on the chosen line are exact at any consecutive change of the short direction. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem scaled (d : det U V W=0) (h : Patch.center U V W t w z=0)
    (k : cross U V ≠ 0) (x : dot U P=E*t) (y : dot V P=E*w) :
    dot W P=E*z := by
  apply center_unique k d
  rw [x,y,show Patch.center U V W (E*t) (E*w) (E*z)=E • Patch.center U V W t w z by
    unfold Patch.center
    rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul],h,smul_zero]

def On (T : ℕ → Vec) (r q : ℕ) (W V X : Vec) :=
  dot W X=dot W (T r) ∧ dot V X=dot V (T q)

theorem Axis.switch (e : Axis n T p b a I r q W V)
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

theorem Axis.complete (e : Axis n T p b a I r q W V)
    (x : Dust T p b a I j U) (y : dot W P=E*dot W (T r)) (t : dot U P=E*dot U (atDepth T p j)) :
    dot V P=E*dot V (T q) := by
  obtain ⟨d,h⟩ := e.flat e.left x.wave e.right
  exact scaled d h (e.apart _ _ x.low x.high x.thin) y t

#print axioms scaled
#print axioms Axis.switch
#print axioms Axis.complete
end
end Leap

end ThreeCubesResearch.QC
