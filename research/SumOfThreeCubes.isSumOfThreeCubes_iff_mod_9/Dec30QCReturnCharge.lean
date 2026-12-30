import Dec30QCReturnTurn

/-! All observations across the strip take their exact values at a change of direction. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

variable {B : ℕ → Vec}

theorem center_eval (U V W P : Vec) : Patch.center U V W (dot U P) (dot V P) (dot W P)=
    det U V W • P := by
  ext k
  fin_cases k <;> simp [Patch.center,det,dot,cross] <;> ring

theorem center_unique (e : cross U V ≠ 0) (d : det U V W=0)
    (c : Patch.center U V W (dot U P) (dot V P) t=0) : dot W P=t := by
  have k := center_eval U V W P
  rw [d,zero_smul] at k
  have h : (dot W P-t) • cross U V=0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr (add_left_cancel (show
      dot U P • cross V W + dot V P • cross W U + dot W P • cross U V =
      dot U P • cross V W + dot V P • cross W U + t • cross U V from k.trans c.symm))
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right e)

theorem Turn.charge (r : Turn n T p b i B) (x : b ≤ j) (y : j ≤ 10000000000*b) :
    dot (B j) (atDepth T p (i+1))=dot (B j) (atDepth T p j) := by
  have h := r.lo
  have g := r.hi
  have z := r.run
  obtain ⟨d,c⟩ := z.good.flat (z.up h (by omega))
    (z.up (by omega : b ≤ i+1) (by omega)) (z.up x (by omega))
  have w := (z.short i h).freeze (z.guard i h)
  unfold atDepth at w
  rw [← w] at c
  exact center_unique r.indep d c

#print axioms Turn.charge
end
end Return

end ThreeCubesResearch.QC
