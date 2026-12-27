import Dec27CayleyNormal

/-! A local limit whose direction can be specified at every place. -/

namespace ThreeCubesResearch.Cayley

def h₁ (x k : ℚ) :=
  6*k-12*k*x+4*k*(3*k+2)*x^2-2*k*(9*k+1)*x^3+4*k^2*(3*k+2)*x^4-
  k^2*(12*k+1)*x^5+3*k^3*(2*k+1)*x^6-3*k^4*x^7+k^5*x^8

def h₂ (x k : ℚ) :=
  5*k+2+(-5*k^2-8*k-1)*x-k*(k^2-14*k-7)*x^2-2*k*(2*k^2+8*k+1)*x^3-
  2*k^2*(k^2-7*k-4)*x^4-k^2*(k^2+12*k+1)*x^5-k^3*(k^2-6*k-3)*x^6-
  3*k^4*x^7+k^5*x^8

def h₃ (x k : ℚ) :=
  5*k-2-(k+1)*(5*k-1)*x-k*(k^2-6*k-1)*x^2-2*k^2*(2*k+1)*x^3-
  2*k^3*(k-1)*x^4-k^4*x^5-k^5*x^6

theorem local_rows (x k : ℚ) :
    N x (1+k*x^2) 1=x^4*h₁ x k ∧
    N (1+k*x^2) 1 x=x^3*(-1-2*k+x*h₂ x k) ∧
    N 1 x (1+k*x^2)=x^3*(1-2*k+x*h₃ x k) := by
  unfold N psi h₁ h₂ h₃
  exact ⟨by ring,by ring,by ring⟩

theorem limiting_plane (Y Z k : ℚ) (h : 2*(Y+Z)*k=Z-Y) :
    (-1-2*k)*Y+(1-2*k)*Z=0 ∧ -1-2*k≠1-2*k := by
  constructor
  · linear_combination -h
  · intro he
    have : (2:ℚ)=0 := by linear_combination -he
    exact (by decide : (2:ℚ)≠0) this

theorem edge (y z : ℚ) :
    N 0 y z=0 ∧ N y z 0= -y^2*z^2*(y-z)^3 ∧ N z 0 y= -y^2*z^2*(y-z)^3 := by
  unfold N psi
  exact ⟨by ring,by ring,by ring⟩

theorem tie (y z : ℚ) :
    N y y z= -y^2*z^3*(y-z)^2 ∧ N y z y=y^2*z^3*(y-z)^2 ∧ N z y y=0 := by
  unfold N psi
  exact ⟨by ring,by ring,by ring⟩

#print axioms local_rows
end ThreeCubesResearch.Cayley
