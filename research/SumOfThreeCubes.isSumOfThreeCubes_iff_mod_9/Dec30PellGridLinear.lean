import Dec30PellGridPeriod

/-! Invert the two conjugate linear coordinates on the conic at a split prime. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

section
variable {F : Type*} [Field F] {N a b c v L r x y z f : F}

def line (N v L r a b c : F) := L*c-v^3*N+r*(v*(a-b))

theorem split_identity (xy : x+y= -1) (l : L=v^3*(x-y)^2) (e : r=v^2*(x-y))
    (q : (x-y)^2*z*f=N) :
    let A := f*(x*z-y)^2
    let B := f*(x*y)*(z-1)^2
    let C := f*(x*z-y)*(z-1)
    A+B+C=N ∧
    line N v L r A B C=2*v^3*N*x*z ∧
    line N v L (-r) A B C*z=2*v^3*N*y := by
  have t : y= -1-x := by linear_combination xy
  subst y
  subst L
  subst r
  subst N
  dsimp only [line]
  constructor
  · ring
  constructor <;> ring

theorem unique {A B C : F} (vn : v≠0) (ln : L≠0) (rn : 2*r≠0)
    (level : a+b+c=N) (lev : A+B+C=N)
    (h : line N v L r a b c=line N v L r A B C)
    (g : line N v L (-r) a b c=line N v L (-r) A B C) :
    a=A ∧ b=B ∧ c=C := by
  unfold line at h g
  have t : (2:F)≠0 := left_ne_zero_of_mul rn
  have c0 : c=C := by
    apply mul_left_cancel₀ (mul_ne_zero t ln)
    linear_combination h+g
  have e : a-b=A-B := by
    apply mul_left_cancel₀ (mul_ne_zero rn vn)
    linear_combination h-g
  have aa : a=A := by
    apply mul_left_cancel₀ t
    linear_combination level-lev+e-c0
  exact ⟨aa,by linear_combination level-lev-aa-c0,c0⟩

#print axioms split_identity
#print axioms unique
end

end ThreeCubesResearch.PellGrid
