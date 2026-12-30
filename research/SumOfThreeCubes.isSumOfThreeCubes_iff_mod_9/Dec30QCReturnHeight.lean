import Dec30QCReturnCenter

/-! The numerator height of the recovered point is controlled by the square root of the primitive normal height. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem Fit.root (a : Fit p i (x^k)) (s : i ≤ j*k) (pk : 0 < k) : Fit p j x := by
  have g := (a.mono s).le
  rw [abs_pow,pow_mul] at g
  refine ⟨a.prime,?_⟩
  exact le_of_not_gt fun b => g.not_gt (pow_lt_pow_left₀ b (by positivity) pk.ne')

theorem Fit.divisor (a : Fit p i x) (n : x ≠ 0) (d : y ∣ x) : Fit p i y :=
  a.reduce (Int.le_of_dvd (abs_pos.mpr n) ((abs_dvd_abs _ _).mpr d))

theorem Center.nn (e : Center n t W A D) : n ≠ 0 := by
  intro z
  exact nonzero_cubes (e.nz 0) (e.nz 1) (e.nz 2) (by rw [show A 0^3+A 1^3+A 2^3=cube A from rfl,
    e.level,z,zero_mul])

theorem Center.height (e : Center n t W A D) (a : Fit p i n) (w : Box p j W)
    (s : i+j ≤ k*2) : Box p k A ∧ Fit p (k+1) D := by
  obtain ⟨x,d,h⟩ := e.direction
  have g : Box p k A := by
    intro m
    have r : Fit p (i+j) (A m^2) := by
      rw [show A m^2=x*W m from congrFun h m]
      exact (a.divisor e.nn d).mul (w m)
    exact r.root s (by decide)
  have u : D^3 ∣ cube A := e.level.symm ▸ dvd_mul_left _ _
  have n : cube A ≠ 0 := e.level.symm ▸ mul_ne_zero e.nn (pow_ne_zero 3 e.dn)
  exact ⟨g,(g.cube.divisor n u).root (by omega) (by decide)⟩

theorem Center.normal (e : Center n t W A D) (V : Vec) (u : dot W V=0) :
    polar V A=0 := by
  obtain ⟨x,_,h⟩ := e.direction
  change dot V (Grad A)=0
  rw [h,MeshContact.dot_scale,show dot V W=dot W V by unfold dot;ring,u,mul_zero]

#print axioms Center.height
#print axioms Center.normal

end
end Return

end ThreeCubesResearch.QC
