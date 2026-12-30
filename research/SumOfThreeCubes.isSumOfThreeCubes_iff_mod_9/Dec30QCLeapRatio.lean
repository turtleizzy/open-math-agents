import Dec30QCRimRecurrence

/-! Retaining both entries of the quartic normal ratio gives an archimedean bound independent of the chord length. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem ratio {α : Weights} (e : Cone α A v) (c : Return.common A ≠ 0) (v0 : v ≠ 0)
    (h : α.V=sz v) : |α.l| * sz v^4 ≤ |α.m| * α.B*α.L^472 := by
  obtain ⟨i,j⟩ := max_coord v
  obtain ⟨x,y,t⟩ := e.common i
  have u : 1 ≤ |Return.common A| := abs_pos.mpr c
  have p := sz_pos v0
  apply le_of_mul_le_mul_right _ (pow_pos p 32)
  calc
    _ = |α.l| * (1*sz v^36) := by ring
    _ ≤ |α.l| * (|Return.common A| * sz v^36) := by gcongr
    _ = |α.m| * |x| := by rw [← j,← abs_pow,← abs_mul,← abs_mul,y,abs_mul]
    _ ≤ |α.m| * (α.B*(α.L^472*α.V^32)) := mul_le_mul_of_nonneg_left t (abs_nonneg _)
    _ = _ := by rw [h];ring

theorem weighted (s : 1000 ≤ L) (c : sz A ≤ L) (a : ∀ i, A i ≠ 0)
    (b : ∀ i, Block.coeff A i ≠ 0) (v0 : v ≠ 0) (t : polar v A=0)
    (p : P ≠ 0) (q : cross P (normal A v)=0) :
    ∃ l m : ℤ, l ≠ 0 ∧ m • P=l • normal A v ∧ |l| * sz v^4 ≤ |m| * sz P*L^472 := by
  obtain ⟨j,d⟩ := max_coord P
  have y := sz_pos p
  have w := sz_pos v0
  let α : Weights := ⟨L,sz v,sz P,normal A v j,P j,s,by omega,by omega⟩
  have z : Cone α A v := by
    refine ⟨fun i => Bnd.low α ((coord _ _).trans c),fun i => Bnd.high α (coord _ _),
      t,fun i => ⟨P i,?_,?_⟩⟩
    · exact (cross_coord q j i).trans (mul_comm _ _)
    · simpa [α] using coord P i
  have nz : α.l ≠ 0 := abs_pos.mp (d.symm ▸ y)
  have g : Return.common A ≠ 0 :=
    mul_ne_zero (mul_ne_zero (factor_ne a b 0) (factor_ne a b 1)) (factor_ne a b 2)
  exact ⟨α.l,α.m,nz,funext fun i => (mul_comm _ _).trans (cross_coord q i j),ratio z g v0 rfl⟩

#print axioms ratio
#print axioms weighted
end
end Leap

end ThreeCubesResearch.QC
