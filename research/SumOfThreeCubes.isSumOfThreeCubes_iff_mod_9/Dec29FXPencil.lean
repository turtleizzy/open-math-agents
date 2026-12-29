import Dec29FXWitt

/-!
The elliptic normal sextic in the six-dimensional orthogonal space.
We use quadrics on the Fermat plane and a cyclic conic projection.
-/

namespace ThreeCubesResearch.FX.Pencil

open Matrix ThreeCubesResearch.FX.Witt ThreeCubesResearch.FX.Gauss

variable {R : Type*} [CommRing R]

def F (x : Tri R) : R := x.1^3+x.2.1^3+x.2.2^3
def s (x : Tri R) : R := x.1+x.2.1+x.2.2
def e (x : Tri R) : R := x.1*x.2.1+x.2.1*x.2.2+x.2.2*x.1
def rot (x : Tri R) : Tri R := (x.2.1, x.2.2, x.1)
def delta (x : Tri R) : Tri R :=
  (3*x.1-s x, 3*x.2.1-s x, 3*x.2.2-s x)
def conic (d : Tri R) : Tri R := (d.1*d.2.1, d.2.1*d.2.2, d.2.2*d.1)
def V (x : Tri R) : Tri R := conic (delta x)

def M (x : Tri R) : Mat R := A x 0 0
def J (R : Type*) [CommRing R] : Mat R := M (1,1,1)
def Q (x : Tri R) : Mat R := J R * M x
def P (x : Tri R) : Mat R := M x * M x * (J R * J R)

def X (x : Tri R) : Tri R :=
  (x.1^2+2*x.1*x.2.1-x.1*x.2.2+x.2.1^2-x.2.1*x.2.2+x.2.2^2,
   -x.1^2+x.1*x.2.1+x.1*x.2.2+2*x.2.1^2-2*x.2.1*x.2.2+2*x.2.2^2,
   2*x.1^2+x.1*x.2.1-2*x.1*x.2.2-x.2.1^2+x.2.1*x.2.2+2*x.2.2^2)

theorem conic_sum (d : Tri R) : e (conic d)=s d*(d.1*d.2.1*d.2.2) := by
  simp [e,conic,s]
  ring

theorem projected (x : Tri R) : e (V x)=0 := by
  rw [V,conic_sum]
  simp [s,delta]
  ring

theorem fibers (a b t : R) :
    F (t+a,t+b,t-a-b) = 3*(t^3+2*(a^2+a*b+b^2)*t-a*b*(a+b)) := by
  simp [F]
  ring

theorem matrix_cube (x : Tri R) : M x * M x * M x = F x • (1 : Mat R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M,A,F] <;> ring

theorem M_det (x : Tri R) : (M x).det=F x := level x

theorem Q_det (x : Tri R) : (Q x).det = 3*F x := by
  rw [Q,J,det_mul,M_det,M_det]
  simp [F]
  ring

theorem P_det (x : Tri R) : (P x).det = 9*F x^2 := by
  rw [P,J,det_mul,det_mul,det_mul,M_det,M_det]
  simp [F]
  ring

theorem kernel (x : Tri R) : M x * P x = F x • (J R * J R) := by
  rw [P,← mul_assoc,← mul_assoc (M x) (M x) (M x),matrix_cube,smul_mul_assoc,one_mul]

theorem matrix_coords (x : Tri R) : P x = A (X x) (V x) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P,J,M,A,X,V,conic,delta,s] <;> ring

theorem base_test (x a u : Tri R) :
    (P x * A a u 0).trace = dot u (V x) := by
  rw [matrix_coords,pairing]
  simp [dot]

theorem orthonormal (w u : Tri R) (hw : e w=0) :
    let t := (dot w u, dot (rot w) u, dot (rot (rot w)) u)
    s t = s w*s u ∧ e t = (s w)^2 * e u := by
  dsimp
  simp only [rot,dot,s,e] at *
  constructor
  · ring
  · linear_combination (u.1^2+u.2.1^2+u.2.2^2-u.1*u.2.1-u.1*u.2.2-u.2.1*u.2.2)*hw

theorem cubic_level (x u : Tri R) (t : R) :
    (A x u 0 - t • (1 : Mat R)).det =
      (A x u 0).det - (t^3-s u*t^2+e u*t) := by
  simp [A,det_fin_three,s,e]
  ring

theorem quadratic_disc (u : Tri R) (t : R) :
    (u.1-u.2.1-u.2.2+t)^2-4*(u.2.1-t)*(u.2.2-t) =
      s u^2-4*e u+2*s u*t-3*t^2 := by
  simp [s,e]
  ring

#print axioms conic_sum
#print axioms projected
#print axioms fibers
#print axioms matrix_cube
#print axioms M_det
#print axioms Q_det
#print axioms P_det
#print axioms kernel
#print axioms matrix_coords
#print axioms base_test
#print axioms orthonormal
#print axioms cubic_level
#print axioms quadratic_disc

end ThreeCubesResearch.FX.Pencil
