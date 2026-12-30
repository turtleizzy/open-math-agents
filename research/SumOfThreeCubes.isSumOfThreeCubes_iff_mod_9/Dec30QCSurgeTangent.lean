import Dec30QCSurgeClose

/-! In this range a common affine line with nonzero cubic leading term cannot have a rational tangency. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Touch (n t w : ℤ) (W V : Vec) (h : ℕ) : Prop where
  proof : ∃ P E, E ≠ 0 ∧ cube P=n*E^3 ∧ dot W P=E*t ∧ dot V P=E*w ∧
    polar (cross W V) P=0 ∧ Box 2 h P ∧ Fit 2 h E

theorem Scope.no_touch (e : Scope n T b h) (x : Patch.Wave T (b^2) r W)
    (y : Patch.Wave T (b^2) q V) (l : Box 2 h (cross W V))
    (cf : cube (cross W V) ≠ 0) :
    ¬ Touch n (dot W (T r)) (dot V (T q)) W V h := by
  rintro ⟨P,E,en,level,t,w,d,a,fd⟩
  obtain ⟨i,nz⟩ := exists_coord (show cross W V ≠ 0 by intro h;exact cf (by simp [h,cube]))
  let Y := E • T (full b)-P
  have p := difference (e.test x) t
  have s := difference (e.test y) w
  have k (j) : (↑(full b):ℤ) ∣ cross W V i*(E*T (full b) j-P j)-Y i*cross W V j :=
    param p s i j
  obtain ⟨c,u,m,g⟩ := e.reduce x y a l (l i) nz cf d level k
  exact e.close (l i) nz en fd a u m g k

#print axioms Scope.no_touch
end
end Surge

end ThreeCubesResearch.QC
