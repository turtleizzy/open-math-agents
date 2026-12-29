import Dec29ICNReciprocal

/-! A cube root of the reciprocal unit ratio up to a cube root of unity. -/
namespace ThreeCubesResearch.ICN.Tensor.Pure
open Matrix
variable {R : Type*} [CommRing R]

def angle (w : R) : V R := ![3*w,3,-(1+2*w)]
def kappa (w : R) : V R := prod (sigma w eps) (sigma (w^2) inv)

theorem angle_norm (w : R) (hw : w^2+w+1=0) :
    nm (angle w) = 27*w^2 := by
  simp [nm,angle]
  ring_nf
  linear_combination (72-45*w)*hw

theorem angle_inv (w : R) (hw : w^2+w+1=0) :
    prod (angle w) (angle (w^2)) = (9:R) • one := by
  ext i
  fin_cases i <;> simp [prod,angle,one] <;> ring_nf
  · linear_combination (9*w-27)*hw
  · linear_combination (12*w+3)*hw
  · linear_combination (9-12*w)*hw

theorem angle_sigma (w : R) (hw : w^2+w+1=0) :
    sigma w (angle w) = prod (sigma (w^2) eps) (angle w) := by
  ext i
  fin_cases i <;> simp [prod,angle,eps,sigma] <;> ring_nf
  · linear_combination (-9*w^2+9*w)*hw
  · linear_combination (6*w^3-3*w^2-3*w+6)*hw
  · linear_combination (-3*w^3+3*w^2-2*w-2)*hw

theorem angle_cube (w : R) (hw : w^2+w+1=0) :
    prod (angle w) (prod (angle w) (angle w)) = (27*w^2) • kappa w := by
  ext i
  fin_cases i <;> simp [prod,angle,kappa,eps,inv,sigma] <;> ring_nf
  · linear_combination (-243*w^4+243*w^3-288*w+72)*hw
  · linear_combination (-162*w^6+162*w^5-162*w^3+324*w^2-54*w-81)*hw
  · linear_combination (108*w^4-108*w^3-108*w^2+162*w+27)*hw

/-- Three times the intermediate bilinear map, kept integral. -/
def phase (p : V R) : Mat R :=
  let a := p 0
  let b := p 1
  let c := p 2
  !![2*a+3*b, 3*b+3*c, 6*a+3*b-9*c;
    -a+3*b+6*c, 3*a-6*c, 3*a+3*b;
    -a+3*c, 3*a+6*b+3*c, -6*b-9*c]

theorem phase_total (p v : V R) :
    h (phase p *ᵥ v) = 3*h (P p *ᵥ v) := by
  simp only [h, Matrix.mulVec, vec3_dotProduct]
  simp [phase,P]
  ring

theorem phase_angle (w : R) (hw : w^2+w+1=0) (p v : V R) :
    eta w (phase p *ᵥ v) = prod (angle w)
      (prod (sigma w (alpha p)) (sigma (w^2) (alpha v))) 1 := by
  simp only [eta, Matrix.mulVec, vec3_dotProduct]
  simp [phase,prod,sigma,alpha,angle]
  ring_nf
  linear_combination (-p 0*v 0 + 6*p 0*v 2 + 3*p 1*v 0 + 3*p 1*v 1 + 3*p 1*v 2
    - 9*p 2*w^5*v 2 + 9*p 2*w^4*v 2 + 3*p 2*v 1 - 9*p 2*v 2
    + w^3*(6*p 0*v 2 + 9*p 1*v 2)
    + w^2*(-3*p 0*v 2 + 6*p 1*v 1 - 9*p 1*v 2 + 9*p 2*v 1 - 9*p 2*v 2)
    + w*(3*p 0*v 1 - 3*p 0*v 2 - 3*p 1*v 1 + 6*p 2*v 0 - 9*p 2*v 1 + 9*p 2*v 2))*hw

def phaseL (v : V R) : Mat R :=
  let x := v 0
  let y := v 1
  let z := v 2
  !![2*x+6*z, 3*x+3*y+3*z, 3*y-9*z;
    -x+3*y+3*z, 3*x+3*z, 6*x-6*y;
    -x+3*y, 6*y-6*z, 3*x+3*y-9*z]

def phaseM (X : V R) : Mat R :=
  let x := X 0
  let y := X 1
  let z := X 2
  !![2*x-y-z, 3*y+3*z, 6*x+3*y;
    3*x+3*y, 3*x+6*z, 3*x+3*y-6*z;
    6*y+3*z, 3*x-6*y+3*z, -9*x-9*z]

theorem phase_pair (v p : V R) : phase p *ᵥ v = phaseL v *ᵥ p := by
  ext i
  simp only [Matrix.mulVec, vec3_dotProduct]
  fin_cases i <;> simp [phase,phaseL] <;> ring

theorem phase_pair' (p X : V R) : (phase p)ᵀ *ᵥ X = (phaseM X)ᵀ *ᵥ p := by
  ext i
  simp only [Matrix.mulVec, vec3_dotProduct]
  fin_cases i <;> simp [phase,phaseM] <;> ring

theorem phase_det_L (v : V R) :
    (phaseL v).det = 9*(v 0^3 - 3*v 1^3 + 9*v 2^3) := by
  simp [det_fin_three,phaseL]
  ring

theorem phase_det_M (X : V R) :
    (phaseM X).det = -9*(2*F X + 3*(X 0^2*X 2 + X 1^2*X 0 + X 2^2*X 1)
      - 6*X 0*X 1*X 2) := by
  simp [det_fin_three,phaseM,F]
  ring

#print axioms angle_norm
#print axioms angle_inv
#print axioms angle_sigma
#print axioms angle_cube
#print axioms phase_total
#print axioms phase_angle
#print axioms phase_pair
#print axioms phase_pair'
#print axioms phase_det_L
#print axioms phase_det_M
end ThreeCubesResearch.ICN.Tensor.Pure
