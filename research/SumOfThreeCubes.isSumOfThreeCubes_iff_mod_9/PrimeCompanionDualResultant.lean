import CubicPath

/-! Exact dual-Fermat certificate for the common prime powers of two chords. -/
namespace ThreeCubesResearch.PrimeCompanionDualResultant
variable {R : Type*} [CommRing R]
abbrev Vec (R : Type*) := Fin 3 → R

def dot (u v : Vec R) : R := u 0*v 0+u 1*v 1+u 2*v 2
def cross (u v : Vec R) : Vec R :=
  ![u 1*v 2-u 2*v 1,u 2*v 0-u 0*v 2,u 0*v 1-u 1*v 0]
def dual (v : Vec R) : R :=
  v 0^6+v 1^6+v 2^6-2*(v 0^3*v 1^3+v 1^3*v 2^3+v 2^3*v 0^3)

theorem at_squares (x : Vec R) :
    dual (fun i => (x i)^2) =
      (x 0^3+x 1^3+x 2^3)*(x 0^3+x 1^3-x 2^3)*
      (x 0^3-x 1^3+x 2^3)*(x 0^3-x 1^3-x 2^3) := by
  dsimp [dual]
  ring

theorem triple (u v w : Vec R) (i : Fin 3) :
    cross u (cross v w) i = dot u w*v i-dot u v*w i := by
  fin_cases i <;> dsimp [cross,dot] <;> ring

theorem proportional (u v w : Vec R) (hv : dot u v = 0) (hw : dot u w = 0)
    (i j : Fin 3) : u i * cross v w j = cross v w i * u j := by
  let t := cross v w
  have h (l : Fin 3) : cross u t l = 0 := by
    dsimp [t]
    rw [triple,hv,hw]
    ring
  have h0 : u 1*t 2-u 2*t 1=0 := h 0
  have h1 : u 2*t 0-u 0*t 2=0 := h 1
  have h2 : u 0*t 1-u 1*t 0=0 := h 2
  change u i*t j=t i*u j
  fin_cases i <;> fin_cases j
  · exact mul_comm ..
  · change u 0*t 1=t 0*u 1
    linear_combination h2
  · change u 0*t 2=t 0*u 2
    linear_combination -h1
  · change u 1*t 0=t 1*u 0
    linear_combination -h2
  · exact mul_comm ..
  · change u 1*t 2=t 1*u 2
    linear_combination h0
  · change u 2*t 0=t 2*u 0
    linear_combination h1
  · change u 2*t 1=t 2*u 1
    linear_combination -h0
  · exact mul_comm ..

theorem scale_dual (k : R) (v : Vec R) : dual (fun j => k*v j)=k^6*dual v := by
  dsimp [dual]
  ring

/-- Over Z/p^a, any unit coordinate of the primitive incoming squared
vector therefore forces the dual sextic on the two-anchor joining line to
vanish. No division and no field hypothesis are needed in the identity. -/
theorem common_power (u v w : Vec R) (hv : dot u v = 0) (hw : dot u w = 0)
    (hu : dual u = 0) (i : Fin 3) : (u i)^6*dual (cross v w) = 0 := by
  have eq : (fun j => u i*cross v w j) = (fun j => cross v w i*u j) :=
    funext (proportional u v w hv hw i)
  calc
    (u i)^6*dual (cross v w) = dual (fun j => u i*cross v w j) := (scale_dual ..).symm
    _ = dual (fun j => cross v w i*u j) := congrArg dual eq
    _ = 0 := by rw [scale_dual,hu,mul_zero]

#print axioms at_squares
#print axioms common_power
end ThreeCubesResearch.PrimeCompanionDualResultant
