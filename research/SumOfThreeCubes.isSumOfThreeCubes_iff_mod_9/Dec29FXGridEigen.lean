import Dec29FXGridCofactor

/-!
Eigenvectors of the hollow matrix
  [ 0 a x ]
  [ y 0 b ]
  [ c z 0 ].
Rows of its diagonalizing matrix are only determined up to independent
nonzero scalars. Determinant and permanent acquire the same factor.
-/

namespace ThreeCubesResearch.FX.Grid

section
variable {R : Type*} [CommRing R]

def posTerms (A B C : Row R) :=
  A.x*B.y*C.z + A.y*B.z*C.x + A.z*B.x*C.y

def negTerms (A B C : Row R) :=
  A.x*B.z*C.y + A.y*B.x*C.z + A.z*B.y*C.x

def detRows (A B C : Row R) := posTerms A B C - negTerms A B C
def perRows (A B C : Row R) := posTerms A B C + negTerms A B C

def eigen (a b x z r : R) : Row R :=
  ⟨r^2-b*z,r*a+x*z,a*b+r*x⟩

theorem eigenvector {a b c x y z r : R} (hs : b*z+c*x+a*y=0)
    (hr : a*b*c+x*y*z=r^3) :
    let V := eigen a b x z r
    (⟨V.y*y+V.z*c,V.x*a+V.z*z,V.x*x+V.y*b⟩ : Row R) = scale r V := by
  dsimp [eigen,scale]
  congr 1
  · linear_combination r*hs + hr
  · ring
  · ring

theorem singular_chart {a b c x y z : R} (hs : b*z+c*x+a*y=0)
    (h : x^2*z = a^2*b) :
    (b*z)^3=(a*b*c+x*y*z)^2 := by
  linear_combination (b*z*(b*z-c*x-a*y))*hs + (b*c^2-y^2*z)*h

theorem det_eigen (a b x z r s t : R) :
    detRows (eigen a b x z r) (eigen a b x z s) (eigen a b x z t) =
      (s-r)*(t-r)*(t-s)*(x^2*z-a^2*b) := by
  unfold detRows posTerms negTerms eigen
  ring

theorem per_eigen_polynomial (a b x z r s t : R) :
    let S := r+s+t
    let P := r*s+r*t+s*t
    let M := r*s*t
    let H := b*z
    let J := x^2*z+a^2*b
    let L := a*b*x*z
    perRows (eigen a b x z r) (eigen a b x z s) (eigen a b x z t) =
      -6*H*L-2*H*J*S-2*H*a*x*P+2*L*(S^2-2*P)+J*(S*P-3*M)+2*a*x*M*S := by
  dsimp only
  unfold perRows posTerms negTerms eigen
  ring

theorem per_eigen {a b c x y z r s t : R} (hY : b*z+c*x+a*y=0)
    (hs : r+s+t=0) (hp : r*s+r*t+s*t=0) (hm : r*s*t=a*b*c+x*y*z) :
    perRows (eigen a b x z r) (eigen a b x z s) (eigen a b x z t) =
       3*(a*b*c-x*y*z)*(x^2*z-a^2*b) := by
  rw [per_eigen_polynomial]
  rw [hs,hp,hm]
  linear_combination (-6*a*b*x*z)*hY

theorem cubic_spectrum (r : R) {w : R} (hw : w^2+w+1=0) :
    r+w^2*r+w*r=0 ∧ r*(w^2*r)+r*(w*r)+(w^2*r)*(w*r)=0 ∧
    r*(w^2*r)*(w*r)=r^3 ∧
    (w^2*r-r)*(w*r-r)*(w*r-w^2*r)=3*(w-w^2)*r^3 := by
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination r*hw
  · linear_combination w*r^2*hw
  · linear_combination (w-1)*r^3*hw
  · linear_combination (-w^3+3*w^2-2*w)*r^3*hw

theorem row_rescaling (D E F : Row R) (r s t : R) :
    detRows (scale r D) (scale s E) (scale t F) = r*s*t*detRows D E F ∧
    perRows (scale r D) (scale s E) (scale t F) = r*s*t*perRows D E F := by
  unfold detRows perRows posTerms negTerms scale
  constructor <;> ring

end

#print axioms eigenvector
#print axioms singular_chart
#print axioms det_eigen
#print axioms per_eigen_polynomial
#print axioms per_eigen
#print axioms cubic_spectrum
#print axioms row_rescaling

end ThreeCubesResearch.FX.Grid
