import Dec28SpinForms

/-! Explicit homogeneous coordinates for the standard cyclic frame at any triple. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra

def energy (x y : ℤ) := x^2-x*y+y^2

def source (x y z : ℤ) := x^3+y^3+z^3

def first (x y : ℤ) : Eis := ⟨x,x-y⟩

def last (x y z : ℤ) : Eis := ⟨-energy x y-(x-y)*z,y*z⟩

def middle (x y z : ℤ) : Eis :=
  ⟨y*(energy x y-z^2),(y-z)*energy x y-x*z^2⟩

def base (x y z : ℤ) : Eis := (D x y z:Eis) * ell y z x

theorem energy_first (x y : ℤ) : (first x y).norm=energy x y := by
  rw [norm_formula]; simp only [first,energy]; ring

theorem area_first (x y z : ℤ) :
    cross (first x y) (last x y z)=(x-y+z)*energy x y := by
  simp only [cross,first,last,energy]
  ring

set_option maxHeartbeats 4000000

theorem seed (x y z : ℤ) :
    System (source x y z) (D x y z) (base x y z) (first x y) (middle x y z) (last x y z) := by
  refine ⟨dvd_mul_right _ _,?_,?_,?_⟩
  · simp [lowForm,polar,norm_formula,pow_succ,first,middle,last,base,ell,source,energy,D]
    ring
  · simp [highForm,polar,norm_formula,pow_succ,first,middle,last,base,ell,source,energy,D]
    ring
  · apply QuadraticAlgebra.ext <;>
      simp [detForm,pow_succ,first,middle,last,base,ell,source,energy,D] <;> ring

end ThreeCubesResearch.Spin
