import Dec30QCLocalReturns

/-! Every rational local limit has a nontrivial integral relation among the three squared coordinates. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem fit (hp : p.Prime) (x : ℤ) : Fit p x.natAbs x := by
  have y : x.natAbs ≤ p^x.natAbs :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le _)
  exact ⟨hp,by simpa using (show (x.natAbs:ℤ) ≤ (p:ℤ)^x.natAbs by exact_mod_cast y)⟩

theorem bound (hp : p.Prime) (V : Vec) : Box p (sz V).natAbs V :=
  Box.of_size hp ((le_abs_self _).trans (fit hp _).le)

theorem axis_change (i : Fin 3) (k : V i ≠ 0) (z : W i=0) (u : W ≠ 0) :
    cross V W ≠ 0 := by
  intro q
  apply u
  ext j
  apply (mul_eq_zero.mp (show V i*W j=0 from ?_)).resolve_left k
  rw [cross_coord q i j,z,mul_zero]

theorem ann_exists (V : Vec) : ∃ W : Vec, W ≠ 0 ∧ dot W V=0 := by
  by_cases y : V=0
  · exact ⟨axis 0,fun x => by simpa [axis] using congrFun x 0,by simp [y,dot]⟩
  obtain ⟨i,h⟩ := exists_coord y
  have z : i ≠ i+1 := (by decide : ∀ i : Fin 3, i ≠ i+1) i
  have a := axis_change i h (W:=axis (i+1)) (by simp [axis,z])
    (fun x => by simpa [axis] using congrFun x (i+1))
  exact ⟨_,a,(swap_dot _ _).trans (vanishing _ _)⟩

theorem rational_relation (row : Row n T) (hp : p.Prime) (f : Rotor.RationalAt T p) :
    ¬ Free T p := by
  obtain ⟨D,A,dn,a⟩ := f
  obtain ⟨W,w,d⟩ := ann_exists (Grad A)
  intro e
  obtain ⟨i,y⟩ := e W w
  let j := (D^2).natAbs+i
  have h : Near p j A (D • atDepth T p j) := Near.of_dvd (a j)
  have z := (h.polar W).dvd
  change polar W A=0 at d
  rw [d,sub_zero,Stride.polar_scale] at z
  have r := (fit hp (D^2)).cancel (pow_ne_zero 2 dn) (le_rfl : (D^2).natAbs+i ≤ j) z
  exact y ((dvd_sub_right r).mp ((deeper row hp (by unfold j;omega : i ≤ j)).polar W).symm.dvd)

#print axioms rational_relation
end
end Local

end ThreeCubesResearch.QC
