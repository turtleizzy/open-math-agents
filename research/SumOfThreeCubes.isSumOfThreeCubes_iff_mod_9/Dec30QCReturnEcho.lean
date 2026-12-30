import Dec30QCReturnRun

/-! Overlapping observation intervals force a widely separated pair on the same projective line. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

variable {B : ℕ → Vec}

theorem Run.echo (r : Run n T p a B) :
    ∃ j : ℕ, a ≤ j ∧ cross (B j) (B (10000000000*j))=0 := by
  by_contra! e
  let L := cross (B a) (B (10000000000*a))
  have k (j : ℕ) (s : a ≤ j) : dot L (B j)=0 ∧ dot L (B (10000000000*j))=0 := by
    induction j, s using Nat.le_induction with
    | base =>
      unfold L
      constructor <;> simp [cross,dot] <;> ring
    | succ j s ih =>
      have g := r.after s
      have d (m : ℕ) (l : j ≤ m) (u : m ≤ 10000000000*(j+1)) : dot L (B m)=0 :=
        in_span (e j s) (g.good.flat (g.up le_rfl (by omega))
          (g.up (by omega : j ≤ 10000000000*j) (by omega)) (g.up l u)).1 ih.1 ih.2
      exact ⟨d _ (by omega) (by omega),d _ (by omega) le_rfl⟩
  exact r.leave (e a le_rfl) (fun j s => (k j s).1)

theorem along (z : V ≠ 0) (e : cross U V=0) (f : cross V W=0) : cross U W=0 := by
  obtain ⟨i,nz⟩ := exists_coord z
  have h : V i • U=U i • V := by
    ext k
    exact (mul_comm _ _).trans (cross_coord e k i)
  have r : V i • cross U W=0 := by
    rw [← cross_smul,h,cross_smul,f,smul_zero]
  exact (smul_eq_zero.mp r).resolve_left nz

theorem diag (W : Vec) : cross W W=0 := by
  ext i;fin_cases i <;> simp [cross] <;> ring

#print axioms Run.echo
#print axioms along
end
end Return

end ThreeCubesResearch.QC
