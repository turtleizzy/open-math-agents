module

public import RamifiedTripling
import Mathlib.Tactic

namespace ThreeCubesResearch.RamifiedTripling

public theorem eisenstein_cube {R : Type*} [CommRing R] (x y w : R) (hw : w^2+w+1=0) :
    (x+y*w)^3=(x^3+y^3-3*x*y^2)+3*x*y*(x-y)*w := by
  linear_combination (3*x*y^2+y^3*(w-1))*hw

/-- The cube of the Fourier coordinate is the Eisenstein integer gamma times its norm. -/
public theorem fourier {R : Type*} [CommRing R] (a b c g h S w : R) (hw : w^2+w+1=0)
    (sm : a+b+c=2*S) (gm : M a b c=g*L a b c) (hn : N a b c=h*L a b c) :
    ((a-c)+(b-c)*w)^3=L a b c*((2*S-3*h)+3*(g-h)*w) := by
  rw [eisenstein_cube _ _ _ hw]
  calc
    _ = L a b c*(a+b+c)-3*N a b c+3*(M a b c-N a b c)*w := by unfold L M N;ring
    _ = _ := by rw [sm,gm,hn];ring

public theorem gamma_norm {R : Type*} [CommRing R] (S g h : R) :
    (2*S-3*h)^2-(2*S-3*h)*(3*(g-h))+(3*(g-h))^2 =
      (2*S)^2-3*(2*S*(g+h)-3*(g^2-g*h+h^2)) := by ring

public theorem divide_ramified (a b A B : ℤ) (ar : 3*A=2*b-a) (br : 3*B=b-2*a) :
    a=A-2*B ∧ b=2*A-B ∧ a^2-a*b+b^2=3*(A^2-A*B+B^2) := by
  have x : a=A-2*B := by omega
  have y : b=2*A-B := by omega
  exact ⟨x,y,by rw [x,y];ring⟩

#print axioms fourier
#print axioms gamma_norm
#print axioms divide_ramified
end ThreeCubesResearch.RamifiedTripling
