import Dec27Cayley

/-! A homogeneous normal for the projection of the four linear forms. -/

noncomputable section
namespace ThreeCubesResearch.Cayley

def A (x y z : ℚ) := x^2*(y+z-x)
def B (x y z : ℚ) := x^2*(x-y)*(x-z)

def row (f : ℚ → ℚ → ℚ → ℚ) (x y z : ℚ) := f y z x+f z x y-f x y z

def psi (x y z : ℚ) :=
  (y+z)*(x-y-z)^3+2*y*z*(2*x-y-z)*(x-y-z)+2*(y*z)^2
def N (x y z : ℚ) := x^2*(z-y)*psi x y z

theorem rows (x y z l m : ℚ) :
    4*val x y z l m=row A x y z*l+row B x y z*m := by
  have h (a b c : ℚ) :
      2*(val b c a l m+val c a b l m)=A a b c*l+B a b c*m := by
    rw [opposite]
    unfold A B
    ring
  unfold row
  linear_combination h y z x + h z x y - h x y z

theorem cross (x y z : ℚ) :
    row A y z x*row B z x y-row A z x y*row B y z x=2*N x y z := by
  unfold row A B N psi
  ring

private theorem ortho (a b c p q r x y z : ℚ)
    (h1 : b*r-c*q=2*x) (h2 : c*p-a*r=2*y) (h3 : a*q-b*p=2*z) :
    x*a+y*b+z*c=0 ∧ x*p+y*q+z*r=0 := by
  constructor
  · linear_combination (-a*h1-b*h2-c*h3)/2
  · linear_combination (-p*h1-q*h2-r*h3)/2

theorem normal (x y z l m : ℚ) :
    N x y z*val x y z l m + N y z x*val y z x l m + N z x y*val z x y l m=0 := by
  obtain ⟨u,v⟩ := ortho _ _ _ _ _ _ _ _ _ (cross x y z) (cross y z x) (cross z x y)
  linear_combination (N x y z*rows x y z l m+N y z x*rows y z x l m+
    N z x y*rows z x y l m+l*u+m*v)/4

theorem inverse {x y z X Y Z : ℚ} (hn : N x y z≠0)
    (h : N x y z*X+N y z x*Y+N z x y*Z=0) :
    ∃ l m : ℚ, val x y z l m=X ∧ val y z x l m=Y ∧ val z x y l m=Z := by
  let l := 2*(Y*row B z x y-Z*row B y z x)/N x y z
  let m := 2*(Z*row A y z x-Y*row A z x y)/N x y z
  have hl : l*N x y z=2*(Y*row B z x y-Z*row B y z x) := div_mul_cancel₀ _ hn
  have hm : m*N x y z=2*(Z*row A y z x-Y*row A z x y) := div_mul_cancel₀ _ hn
  have hy : val y z x l m=Y := by
    apply mul_left_cancel₀ hn
    linear_combination (N x y z*rows y z x l m+row A y z x*hl+
      row B y z x*hm+2*Y*cross x y z)/4
  have hz : val z x y l m=Z := by
    apply mul_left_cancel₀ hn
    linear_combination (N x y z*rows z x y l m+row A z x y*hl+
      row B z x y*hm+2*Z*cross x y z)/4
  refine ⟨l,m,?_,hy,hz⟩
  apply mul_left_cancel₀ hn
  have e := normal x y z l m
  rw [hy,hz] at e
  linear_combination e-h

#print axioms normal
#print axioms inverse
end ThreeCubesResearch.Cayley
