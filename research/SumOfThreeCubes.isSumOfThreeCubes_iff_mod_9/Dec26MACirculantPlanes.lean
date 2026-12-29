import Dec26MACirculant

/-! A homogeneous polynomial parametrization of all rational circulant planes.
The parameters i, j, t have a direct inverse on every chart with t nonzero. -/
namespace ThreeCubesResearch.Circulant

section
variable {K : Type*} [CommRing K]

def eisen (i j : K) := i^2+i*j+j^2
def A (i j t : K) := t^3+(2*i+j)*eisen i j
def B (i j t : K) := t^3-(i+2*j)*eisen i j
def C (i j t : K) := t^3-(i-j)*eisen i j
def T (i j t : K) := 3*t*eisen i j

theorem factor (a e s : K) :
    N a e s=(a+e+s)*eisen (a-s) (s-e) ∧
    3*J a e s=eisen (a-s) (s-e)-((a-s)-(s-e))*(a+e+s) := by
  unfold N eisen J
  exact ⟨by ring,by ring⟩

theorem parameter (i j t : K) :
    N (A i j t) (B i j t) (C i j t)=T i j t^3 ∧
    J (A i j t) (B i j t) (C i j t)=
      3*eisen i j*(eisen i j^2-(i-j)*t^3) := by
  unfold N A B C T J eisen
  exact ⟨by ring,by ring⟩

theorem param_inverse {a e s t : K} (h : N a e s=t^3) :
    let i := a-s
    let j := s-e
    let d := 3*eisen i j
    A i j t=d*a ∧ B i j t=d*e ∧ C i j t=d*s ∧ T i j t=d*t := by
  dsimp only
  unfold A B C T
  rw [←h,(factor a e s).1]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem equal_gaps (u h : K) :
    N (3*u*h^3+u) (3*u*h^3-u) (3*u*h^3)=(3*u*h)^3 ∧
    J (3*u*h^3+u) (3*u*h^3-u) (3*u*h^3)=u^2 := by
  unfold N J
  exact ⟨by ring,by ring⟩

theorem equal_input (u h k : K) :
    N (3*u*h^2+k) (3*u*h^3+u) (3*u*h)-(3*u*h^3-u)^3=
      k^3+u*(3*h*k-u)*(3*h*k-2*u) := by
  unfold N
  ring

end

#print axioms factor
#print axioms parameter
#print axioms param_inverse
#print axioms equal_gaps
#print axioms equal_input
end ThreeCubesResearch.Circulant
