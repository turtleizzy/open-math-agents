import Dec29FXPencil

/-!
Composition on a split pair of the companion symmetric determinant.
-/

namespace ThreeCubesResearch.FX.Pencil

open Matrix ThreeCubesResearch.FX.Witt ThreeCubesResearch.FX.Gauss

variable {R : Type*} [CommRing R]

def pair (x y : Tri R) : R := x.1^2*y.1+x.2.1^2*y.2.1+x.2.2^2*y.2.2
def mix (x y : Tri R) : Mat R := P (x+y)-P x-P y

theorem mix_eq (x y : Tri R) :
    mix x y = (M x*M y+M y*M x)*(J R*J R) := by
  have h : M (x+y)=M x + M y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M,A] <;> ring
  rw [mix,P,P,P,h]
  noncomm_ring

set_option maxHeartbeats 1800000 in
theorem sym_product (x y : Tri R) :
    (M x*M y+M y*M x).det = 9*pair x y*pair y x-F x*F y := by
  simp [M,A,F,pair,det_fin_three]
  ring

theorem mix_det (x y : Tri R) :
    (mix x y).det = 9*(9*pair x y*pair y x-F x*F y) := by
  rw [mix_eq,det_mul,sym_product,det_mul,J,M_det]
  simp [F]
  ring

def lin (x y : Tri R) (k : R) : Tri R :=
  (k*x.1-y.1,k*x.2.1-y.2.1,k*x.2.2-y.2.2)

theorem polar (x y : Tri R) (k : R) (hk : k*F x=3*pair x y) :
    F (lin x y k) = 3*k*pair y x-F y := by
  simp only [F,pair,lin] at *
  linear_combination k^2 * hk

theorem composition (x y : Tri R) (k : R) (hk : k*F x=3*pair x y) :
    (mix x y).det = 9*F x*F (lin x y k) := by
  rw [mix_det,polar x y k hk]
  linear_combination -27 * pair y x * hk

theorem unit_direction (x : Tri R) :
    mix (1,1,1) x = (3:R) • M (x.1+x.2.1,x.2.1+x.2.2,x.2.2+x.1) := by
  rw [mix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M,A,J] <;> ring

#print axioms mix_eq
#print axioms sym_product
#print axioms mix_det
#print axioms polar
#print axioms composition
#print axioms unit_direction

end ThreeCubesResearch.FX.Pencil
