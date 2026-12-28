import Dec26GridQuadratic
import Dec27TransferBasic

/-! A cubic composition and its quadratic factor in the Eisenstein extension. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra

def A (n C D : ℤ) := C^3+n*D^3
def W (n C D : ℤ) := C^3-n*D^3
def B (n C D r : ℤ) := 2*C^3-n*D^3+3*C^2*r^2

def G (n C D r : ℤ) : Vec ℤ := ⟨W n C D+3*C^2*r^2,D*C^2,-D^2*C⟩

def L (C D r : ℤ) : Vec ℤ := ⟨C^2+3*C*r^2,-C*D,D^2⟩

def J (a b : ℤ) : Eis := ⟨a+b,2*b⟩

def join (U V : Vec ℤ) : Vec Eis :=
  ⟨J U.r V.r,J U.s V.s,J U.t V.t⟩

def sum3 (U V : Vec ℤ) : Vec ℤ :=
  ⟨U.r+3*V.r,U.s+3*V.s,U.t+3*V.t⟩

def block (n C D r : ℤ) (U : Vec ℤ) : Vec Eis :=
  join (L C D r) (sc r (mul n U ⟨C,D,0⟩))

def psi (n C D r : ℤ) (U : Vec ℤ) : Eis :=
  N (n:Eis) (block n C D r U)

theorem norm_J (a b : ℤ) : (J a b).norm=a^2+3*b^2 := by
  rw [norm_formula]
  unfold J
  ring

theorem product_J (n : ℤ) (U V : Vec ℤ) :
    NormGrid.R n (join U V) = sum3 (mul n U U) (mul n V V) := by
  apply Vec.ext <;> simp only [NormGrid.R,join,norm_formula,sum3,mul,polar,J] <;> ring

theorem square (n C D r : ℤ) (U : Vec ℤ) (s : mul n U U=⟨C,-D,0⟩) :
    mul n (sc r (mul n U ⟨C,D,0⟩)) (sc r (mul n U ⟨C,D,0⟩)) =
      sc (r^2) (G n C D 0) := by
  have e : mul n (sc r (mul n U ⟨C,D,0⟩)) (sc r (mul n U ⟨C,D,0⟩)) =
      sc (r^2) (mul n (mul n U U) (mul n ⟨C,D,0⟩ ⟨C,D,0⟩)) := by
    apply Vec.ext <;> simp only [mul,sc] <;> ring
  rw [e,s]
  apply Vec.ext <;> simp only [G,W,mul,sc] <;> ring

#print axioms product_J
#print axioms square

end ThreeCubesResearch.CubicBalance
