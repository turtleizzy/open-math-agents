import Dec29ICNTensor

/-! Pure cubic coordinates and a pair of reciprocal unit actions. -/
namespace ThreeCubesResearch.ICN.Tensor.Pure
open Matrix
variable {R : Type*} [CommRing R]

/-- Coordinates in the basis 1,ρ,ρ² with ρ³=3. -/
def prod (x y : V R) : V R :=
  ![x 0*y 0+3*(x 1*y 2+x 2*y 1),
    x 0*y 1+x 1*y 0+3*x 2*y 2,
    x 0*y 2+x 1*y 1+x 2*y 0]

def one : V R := ![1,0,0]
def rho : V R := ![0,1,0]
def eps : V R := ![-2,0,1]
def inv : V R := ![4,3,2]
def alpha (v : V R) : V R := ![v 0,-v 1,v 2]

def tr (u : V R) := 3 * u 0
def nm (u : V R) := u 0^3 + 3*u 1^3 + 9*u 2^3 - 9*u 0*u 1*u 2

def S (v : V R) : V R := ![3*v 2,-v 0,-v 1]
def E (v : V R) : V R := ![-2*v 0-3*v 1,-2*v 1-3*v 2,v 0-2*v 2]
def D (v : V R) : V R :=
  ![4*v 0-6*v 1+9*v 2,-3*v 0+4*v 1-6*v 2,2*v 0-3*v 1+4*v 2]
def rot (X : V R) : V R := ![X 1,X 2,X 0]

theorem prod_comm (u v : V R) : prod u v = prod v u := by
  ext i
  fin_cases i <;> simp [prod] <;> ring

theorem prod_assoc (u v w : V R) : prod (prod u v) w = prod u (prod v w) := by
  ext i
  fin_cases i <;> simp [prod] <;> ring

theorem prod_one (u : V R) : prod u one = u := by
  ext i
  fin_cases i <;> simp [prod,one]

theorem eps_inv : prod (eps : V R) inv = one := by
  ext i
  fin_cases i <;> simp [prod,eps,inv,one] <;> ring

theorem nm_prod (u v : V R) : nm (prod u v) = nm u * nm v := by
  simp [prod,nm]
  ring

theorem nm_eps : nm (eps : V R) = 1 := by simp [nm,eps]; ring

theorem alpha_S (v : V R) : alpha (S v) = prod rho (alpha v) := by
  ext i
  fin_cases i <;> simp [S,alpha,prod,rho]

theorem alpha_E (v : V R) : alpha (E v) = prod eps (alpha v) := by
  ext i
  fin_cases i <;> simp [E,alpha,prod,eps] <;> ring

theorem alpha_D (v : V R) : alpha (D v) = prod inv (alpha v) := by
  ext i
  fin_cases i <;> simp [D,alpha,prod,inv] <;> ring

theorem nm_E (v : V R) : nm (alpha (E v)) = nm (alpha v) := by
  rw [alpha_E, nm_prod, nm_eps, one_mul]

theorem E_D (v : V R) : E (D v) = v := by
  ext i
  fin_cases i <;> simp [E,D] <;> ring

theorem D_E (v : V R) : D (E v) = v := by
  ext i
  fin_cases i <;> simp [E,D] <;> ring

theorem S_cube (v : V R) : S (S (S v)) = (3:R) • v := by
  ext i
  fin_cases i <;> simp [S]

theorem f_S (v : V R) : f (S v) = 3*f v := by
  simp [f,S]
  ring

theorem f_trace (v : V R) :
    27*f v = -tr (prod eps (prod (alpha v) (prod (alpha v) (alpha v)))) -
      6*nm (alpha v) := by
  simp [f,tr,prod,eps,alpha,nm]
  ring

def h (X : V R) := X 0 + X 1 + X 2
def eta (w : R) (X : V R) := X 0 + w * X 1 + w^2 * X 2
def sigma (w : R) (u : V R) : V R := ![u 0,w*u 1,w^2*u 2]

theorem total (p v : V R) :
    h (P p *ᵥ v) = prod eps (prod (alpha p) (alpha v)) 1 := by
  simp only [h, Matrix.mulVec, vec3_dotProduct]
  simp [P,prod,alpha,eps]
  ring

theorem angular (w : R) (hw : w^2 + w + 1 = 0) (p v : V R) :
    eta w (P p *ᵥ v) =
      prod (sigma w (alpha p)) (sigma (w^2) (alpha v)) 1 := by
  simp only [eta, Matrix.mulVec, vec3_dotProduct]
  simp [P,prod,sigma,alpha]
  ring_nf
  simp only [show w^6 = 1 by linear_combination (w^3+1)*(w-1)*hw]
  linear_combination (p 0*v 1 + p 0*v 2 + p 1*v 0 + p 1*v 1 +
    p 2*v 0 - 3*p 2*v 2)*hw

theorem paired (p v : V R) : h (P (E p) *ᵥ D v) = h (P p *ᵥ v) := by
  rw [total, total, alpha_E, alpha_D, prod_assoc, ← prod_assoc (alpha p),
    prod_comm (alpha p) inv, prod_assoc inv, ← prod_assoc eps inv,
    eps_inv, prod_comm one, prod_one]

theorem P_S (p v : V R) : P (S p) *ᵥ v = rot (P p *ᵥ S v) := by
  ext i
  simp only [rot, Matrix.mulVec, vec3_dotProduct]
  fin_cases i <;> simp [P,S] <;> ring

#print axioms prod_comm
#print axioms prod_assoc
#print axioms eps_inv
#print axioms nm_prod
#print axioms nm_E
#print axioms E_D
#print axioms D_E
#print axioms f_S
#print axioms f_trace
#print axioms total
#print axioms angular
#print axioms paired
#print axioms P_S
end ThreeCubesResearch.ICN.Tensor.Pure
