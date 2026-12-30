import Dec30QCLocalGap

/-! A missing coordinate in both observed normals forces both recovered points to have that same missing coordinate. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem Point.cross_zero (g : Point n t W A D) : cross W (Grad A)=0 := by
  obtain ⟨x,_,k⟩ := g.direction
  rw [k]
  ext j
  fin_cases j <;> simp [cross] <;> ring

theorem distinct (h : Touch n t p b W v U P E) (hp : p.Prime)
    (a : Point n t W A D) (k : ¬ Track p (b+1) W U) : D • P ≠ E • A := by
  intro z
  have w := congrArg (fun V => cross W (Grad V)) z
  rw [cross_grad,cross_grad,a.cross_zero,smul_zero] at w
  have x : cross W (Grad P)=0 := by
    ext j
    exact (mul_eq_zero.mp (show D^2*cross W (Grad P) j=0 from congrFun w j)).resolve_left
      (pow_ne_zero _ a.dn)
  apply k
  have g := h.close.grad.cross W
  rw [x,cross_grad] at g
  apply Near.of_dvd
  intro j
  rw [Pi.zero_apply,sub_zero]
  have c : IsCoprime ((p:ℤ)^(b+1)) (E^2) := (h.cop hp _).pow_right
  apply c.dvd_of_dvd_mul_left
  simpa using g.symm.dvd j

theorem tangent_plane (h : Touch n t p b W v U P E) (a : Point n t W A D) :
    polar (D • P-E • A) A=0 := by
  apply a.normal
  rw [show dot W (D • P-E • A)=D*dot W P-E*dot W A by simp [dot];ring,
    h.plane,a.plane]
  ring


theorem Point.support (g : Point n t W A D) (e : ∀ i, W i=0 → v i=0)
    (u : cross W v ≠ 0) (w : polar (cross W v) P=0) (j : Fin 3) (h : A j=0) : P j=0 := by
  obtain ⟨x,d,k⟩ := g.direction
  have nz : x ≠ 0 := fun z => g.nn (by simpa [z] using d)
  have y : W j=0 :=
    (mul_eq_zero.mp (show x*W j=0 from (congrFun k j).symm.trans (by simp [Grad,h]))).resolve_left nz
  have f : cross (cross W v) (axis j)=0 := by
    rw [MeshContact.cross_nested,axis_dot,axis_dot,y,e j y,zero_smul,zero_smul,sub_zero]
  have a := MeshContact.primitive_multiple (show dot (axis j) (axis j)=1 by
    rw [axis_left];simp [axis]) f
  have r : dot (axis j) (cross W v) ≠ 0 := fun b => u (by rw [a,b,zero_smul])
  change dot (cross W v) (Grad P)=0 at w
  rw [a,swap_dot,MeshContact.dot_scale,axis_dot] at w
  simpa [Grad] using (mul_eq_zero.mp w).resolve_left r

#print axioms Point.support
#print axioms distinct

end
end Local

end ThreeCubesResearch.QC
