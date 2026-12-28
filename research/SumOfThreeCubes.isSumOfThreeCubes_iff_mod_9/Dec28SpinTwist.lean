import Dec28SpinSmall
import Dec26GridQuadratic

/-! Three identities intertwining the matrix of a triple with an Eisenstein twist. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra

abbrev EM := Matrix (Fin 3) (Fin 3) Eis

def embed : Mat →+* EM := (Int.castRingHom Eis).mapMatrix

def bar : EM →+* EM := (starRingEnd Eis).mapMatrix

def w : Eis := ⟨0,1⟩

def ell (x y z : ℤ) : Eis := ⟨x-y,z-y⟩

def W (x y z : ℤ) : EM :=
  !![⟨-x+y,-x+z⟩,⟨0,x-y+z⟩,⟨0,-2*y⟩;
     ⟨2*z,0⟩,⟨x,-z⟩,⟨-x-y+z,-x+y-z⟩;
     ⟨-x-y+z,0⟩,⟨z,y⟩,⟨-y,x⟩]

theorem w_three : w^3=1 := by
  apply QuadraticAlgebra.ext <;> norm_num [w,pow_succ]

theorem w_star : star w=w^2 := by
  apply QuadraticAlgebra.ext <;> norm_num [w,pow_succ,star_mk]

theorem bar_embed (T : Mat) : bar (embed T) = embed T := by
  ext i j : 1
  change star ((T i j:Eis)) = _
  rw [star_intCast]
  rfl

set_option maxHeartbeats 1400000

theorem twisted (x y z : ℤ) :
    W x y z * embed (M x y z) = w • (embed (M x y z) * W x y z) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;>
    simp [W,w,M,embed,mul_apply,Fin.sum_univ_three,smul_eq_mul] <;> ring

theorem W_det (x y z : ℤ) :
    (W x y z).det = ((x^3+y^3+z^3 : ℤ):Eis) - ell x y z ^ 3 := by
  apply QuadraticAlgebra.ext <;> simp [W,ell,det_fin_three,pow_succ] <;> ring

def evalQ (r s t : ℤ) (V : EM) : EM :=
  (r:Eis) • (1:EM) + (w^2*(s:Eis)) • V + (w*(t:Eis)) • (V*V)

theorem W_bar (x y z : ℤ) :
    W x y z * bar (W x y z) =
      evalQ (ell x y z).norm (x+y+z) (-2) (embed (M x y z)) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;>
    simp [evalQ, W, w, M, embed, bar, mul_apply, Fin.sum_univ_three, smul_eq_mul, ell,
      starRingEnd_apply, star_mk, pow_two, norm_formula, one_apply] <;> ring

end ThreeCubesResearch.Spin
