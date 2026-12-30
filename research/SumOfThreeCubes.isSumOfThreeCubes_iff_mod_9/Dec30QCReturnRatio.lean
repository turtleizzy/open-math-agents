import Dec30QCReturnPrimitive

/-! The rational projective image of a primitive tangent vector has quartic height up to a fixed center factor. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh
variable {n D E H F L V B m l a b c d x y z t u w : ℤ} {A P M U v W : Vec}
variable {i j k r s : ℕ}
variable {α : Weights}

theorem projective (h : 1000 ≤ L) (c : sz A ≤ L) (a : ∀ i, A i ≠ 0)
    (b : ∀ i, Block.coeff A i ≠ 0) (e : dot U v=1) (t : polar v A=0)
    (p : P ≠ 0) (q : cross P (normal A v)=0) : sz v^4 ≤ sz P*L^472 := by
  obtain ⟨j,d⟩ := max_coord P
  have y := sz_pos p
  have w := sz_pos (MeshContact.dot_ne e)
  let α : Weights := ⟨L,sz v,sz P,normal A v j,P j,h,by omega,by omega⟩
  have z : Cone α A v := by
    refine ⟨fun i => Bnd.low α ((coord _ _).trans c),fun i => Bnd.high α (coord _ _),
      t,fun i => ⟨P i,?_,?_⟩⟩
    · exact (cross_coord q j i).trans (mul_comm _ _)
    · simpa [α] using coord P i
  have nz : α.l ≠ 0 := abs_pos.mp (d.symm ▸ y)
  have g : common A ≠ 0 :=
    mul_ne_zero (mul_ne_zero (factor_ne a b 0) (factor_ne a b 1)) (factor_ne a b 2)
  exact z.height e g nz rfl

theorem transverse_ne (l : W ≠ 0) (z : polar W A=0) (h : cube A ≠ 0) : cross W A ≠ 0 := by
  intro d
  obtain ⟨i,hi⟩ := exists_coord l
  apply mul_ne_zero hi h
  rw [show cube A=polar A A by unfold cube polar; ring,coord_move d,z,mul_zero]

theorem perpendicular (t : polar v A=0) (h : polar W A=0) (e : dot W (term A v)=0) :
    cross (cross W A) (normal A v)=0 := by
  have d : dot W (normal A v)=0 := by
    rw [show dot W (normal A v)=cube A*dot W (term A v)+3*polar A v^2*polar W A by
      simp only [dot,normal,polar];ring,e,h]
    ring
  rw [MeshContact.cross_nested,d,(normal_dot A v t).1]
  simp

#print axioms projective
#print axioms perpendicular

end
end Return

end ThreeCubesResearch.QC
