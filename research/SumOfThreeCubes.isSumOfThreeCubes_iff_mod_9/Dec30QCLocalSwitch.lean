import Dec30QCLocalWalk

/-! Any strip containing a nonparallel pair has a transition whose point meets every observed plane. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

variable {B : ℕ → Vec}

structure Switch (n : ℤ) (T : ℕ → Vec) (p b i : ℕ) (B : ℕ → Vec) : Prop where
  run : Walk n T p b B
  lo : b ≤ i
  hi : i < 10000000000*b
  indep : cross (B i) (B (i+1)) ≠ 0
  pair : cross (B (i+1)) (B (10000000000*b))=0

theorem Walk.switch (r : Walk n T p b B) (d : ∃ k, b ≤ k ∧ k ≤ 10000000000*b ∧ cross (B b) (B k) ≠ 0) :
    ∃ i, Switch n T p b i B := by
  classical
  let j := 10000000000*b
  let out := fun i => cross (B i) (B j) ≠ 0
  obtain ⟨k0,l0,u0,e⟩ := d
  have bj : b ≤ j := by unfold j;omega
  have x : ∃ i, b ≤ i ∧ i ≤ j ∧ out i := by
    by_cases k : out b
    · exact ⟨_,le_rfl,bj,k⟩
    refine ⟨k0,l0,u0,fun v => ?_⟩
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

#print axioms Walk.switch

theorem Switch.charge (r : Switch n T p b i B) (x : b ≤ j) (y : j ≤ 10000000000*b) :
    dot (B j) (atDepth T p (i+1))=dot (B j) (atDepth T p j) := by
  have h := r.lo
  have g := r.hi
  have z := r.run
  obtain ⟨d,c⟩ := z.flat h (by omega) (by omega : b ≤ i+1) (by omega) x (by omega)
  have w := freeze (z.short i h) (z.guard i h)
  unfold atDepth at w
  rw [← w] at c
  exact center_unique r.indep d c

#print axioms Switch.charge
end
end Local

end ThreeCubesResearch.QC
