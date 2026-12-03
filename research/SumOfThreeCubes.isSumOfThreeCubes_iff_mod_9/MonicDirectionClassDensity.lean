import MonicLineCubicFields

/-! Algebraic coordinates for the varying class-number construction. -/
namespace ThreeCubesResearch.MonicDirectionClassDensity

open MonicLineCubicFields

variable {R : Type*} [CommRing R]

def formA (x z : R) := x+z

def formB (x y z : R) := y-3*(x+z)

def formC (x z : R) := 2*x+4*z

def disc (a b c : R) := b^2-4*a*c

theorem residual (x y z : R) :
    disc (formA x z) (formB x y z) (formC x z) =
      (x+y+z)^2-8*(y+z)*(x+z) := by
  unfold disc formA formB formC; ring

theorem inverse (a b k : R) :
    formA (2*a-k) (k-a)=a ∧ formB (2*a-k) (b+3*a) (k-a)=b ∧
    formC (2*a-k) (k-a)=2*k := by
  unfold formA formB formC
  exact ⟨by ring, by ring, by ring⟩

theorem univariate (x y z u : R) :
    level (y+z) (x+z) u-(x^3+y^3+z^3) = (u-(x+y+z))*
      (u^2+(x+y+z)*u+(x+y+z)^2-6*(y+z)*(x+z)) := by
  unfold level; ring

theorem transform (a b c p q r s : R) :
    disc (a*p^2+b*p*r+c*r^2) (2*a*p*q+b*(p*s+q*r)+2*c*r*s)
      (a*q^2+b*q*s+c*s^2) = (p*s-q*r)^2*disc a b c := by
  unfold disc; ring

theorem lift_seed {e : R} (he : e^2=1) (h : R) :
    (e+3*h)^3+e^3+e^3 = 3*e+9*h+27*(e*h^2+h^3) := by
  linear_combination (3*e+9*h)*he

theorem mirror_height (n r v : R) :
    mirror n r v=r^2*v^2*(7*(r-v)^2+2*(r^2+v^2))-6*n*r*v*(r+v)+n^2 := by
  unfold mirror; ring

theorem affine_shift_gap {n r v d s a : R} (h : d*s^2=9*r^2-14*r*v+9*v^2)
    (k : d*(r*v*s-a)^2=mirror n r v) :
    2*r*v*(d*a*s-3*n*(r+v))=d*a^2-n^2 := by
  unfold mirror at k
  linear_combination (r*v)^2*h-k

#print axioms residual
#print axioms inverse
#print axioms univariate
#print axioms transform
#print axioms lift_seed
#print axioms mirror_height
#print axioms affine_shift_gap

end ThreeCubesResearch.MonicDirectionClassDensity
