import Dec30QCReturnStop

/-! The last short observation off the terminal line is followed by an independent one on it. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

variable {B : ℕ → Vec}

structure Turn (n : ℤ) (T : ℕ → Vec) (p b i : ℕ) (B : ℕ → Vec) : Prop where
  run : Run n T p b B
  lo : b ≤ i
  hi : i < 10000000000*b
  indep : cross (B i) (B (i+1)) ≠ 0
  pair : cross (B (i+1)) (B (10000000000*b))=0

theorem Run.turn (r : Run n T p b B) (e : cross (B b) (B (3*b+3)) ≠ 0) :
    ∃ i, Turn n T p b i B := by
  classical
  let j := 10000000000*b
  let out := fun i => cross (B i) (B j) ≠ 0
  have h := r.good.huge
  have bj : b ≤ j := by unfold j;omega
  have x : ∃ i, b ≤ i ∧ i ≤ j ∧ out i := by
    by_cases k : out b
    · exact ⟨_,le_rfl,bj,k⟩
    refine ⟨3*b+3,by omega,by unfold j;omega,fun v => ?_⟩
    exact e (along (r.short j bj).nz (not_not.mp k) (flip_cross v))
  obtain ⟨m,l,u,v⟩ := x
  let i := Nat.findGreatest out j
  have w : m ≤ i := Nat.le_findGreatest u v
  have t : out i := Nat.findGreatest_spec u v
  have ij : i < j :=
    lt_of_le_of_ne (Nat.findGreatest_le _) (fun z => t (by rw [z,diag]))
  have y : cross (B (i+1)) (B j)=0 := by
    by_contra z
    exact (show ¬ i+1 ≤ i from by omega) (Nat.le_findGreatest ij z)
  exact ⟨i,r,l.trans w,ij,fun a => t (along (r.short _ (by omega)).nz a y),y⟩

#print axioms Run.turn
end
end Return

end ThreeCubesResearch.QC
