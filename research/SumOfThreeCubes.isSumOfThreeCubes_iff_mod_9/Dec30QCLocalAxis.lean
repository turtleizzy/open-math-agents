import Dec30QCLocalPair

/-! If the two points share a vanishing coordinate, the primitive chord lies on a fixed binary tangent. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

variable {L : ℤ}

theorem axis_short (j : Fin 3) (a : A j=0) (b : v j=0) (c : cube A ≠ 0)
    (e : dot U v=1) (k : polar v A=0) (g : sz A ≤ L) : sz v ≤ 2*L^2 := by
  let S := cross (Grad A) (axis j)
  have nz : S ≠ 0 := by
    intro q
    have y (i : Fin 3) : A i=0 := by
      have z := cross_coord q i j
      simpa [a,Grad,axis] using z
    exact c (by simp [cube,y])
  have par : cross S v=0 := by
    unfold S
    rw [MeshContact.cross_nested,swap_dot (Grad _),axis_left,b,
      show dot v (Grad A)=0 from k,zero_smul,zero_smul,sub_zero]
  have r := MeshContact.primitive_multiple e par
  have x : dot U S ≠ 0 := fun h => nz (by rw [r,h,zero_smul])
  have sm : sz v ≤ sz S := by
    have y := congrArg sz r
    rw [sc_sz] at y
    have p := abs_pos.mpr x
    exact (le_mul_of_one_le_left (sz_nonneg _) (by omega : 1 ≤ |dot U S|)).trans_eq y.symm
  have f : sz (Grad A) ≤ L^2 := by
    apply FX.Mesh.bound
    intro i
    rw [Grad,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((coord A i).trans g) 2
  have w : sz (axis j) ≤ 1 := by simpa using (axis_size Nat.prime_two j).size
  have m := sz_nonneg (axis j)
  have n := sz_nonneg (Grad A)
  apply (sm.trans (cross_sz _ _)).trans
  simpa using (mul_le_mul (mul_le_mul_of_nonneg_left f (by decide : (0:ℤ) ≤ 2)) w m
    (by positivity))

theorem quartic (h : Chord n D E z A P v) (nc : ∀ x : ℤ, x^3 ≠ n)
    (a : ∀ i, A i=0 → P i=0) (e : dot U v=1) (s : 1000 ≤ L) (c : sz A ≤ L)
    (l : W ≠ 0) (x : polar W A=0) (y : polar W P=0) :
    sz v^4 ≤ sz W*L^474 := by
  by_cases w : ∀ i, A i ≠ 0
  · exact h.quartic nc w e s c l x y
  push Not at w
  obtain ⟨i,t⟩ := w
  have b : v i=0 := by
    have r := congrFun h.along i
    simp [a i t,t] at r
    exact r.resolve_left h.zn
  have g : cube A ≠ 0 := by simpa [h.first,eq_comm] using Rotor.nocube_scale nc h.dn 0
  have k := axis_short i t b g e h.tangent c
  have q := sz_pos l
  have p : 1 ≤ L := by omega
  apply (pow_le_pow_left₀ (sz_nonneg _) k 4).trans
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (by omega : 1 ≤ sz W))
  have d : 2*L^2 ≤ L^3 := (mul_le_mul_of_nonneg_right (by omega : 2 ≤ L)
    (sq_nonneg _)).trans_eq (pow_succ' _ _).symm
  apply (pow_le_pow_left₀ (by positivity) d _).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ p (by decide)

#print axioms quartic
end
end Local

end ThreeCubesResearch.QC
