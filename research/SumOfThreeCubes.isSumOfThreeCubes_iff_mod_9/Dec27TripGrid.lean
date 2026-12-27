import Dec27TripRational

/-! Arithmetic when the sum times the third coordinate denominator is integral. The difference may have any denominator. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

def beta (a u : ℤ) := 11*a*u-8*a^2-8*u^2
def disc (n h A M g k : ℤ) := 3*n*h*M^2*k^2+(5*n*h^3-4*A^3)*g^2

structure Grid (n h A M g k S W : ℤ) : Prop where
  level : 0<n
  pos : 0<h
  den : 0<k
  base : IsCoprime A h
  cop : IsCoprime g k
  pair : M≠0
  diff : g≠0
  source : M*(M^2*k^2+3*h^2*g^2)=4*(n*h^3-A^3)*k^2
  add : S*disc n h A M g k=12*n*(n*h^3-A^3)*k^2
  sub : g*(9*A^3*n*h*M^2*k^2+beta (A^3) (n*h^3)*g^2) =
    3*A^3*k*disc n h A M g k*W

variable {n h A M g k S W : ℤ} (r : Grid n h A M g k S W)
include r

theorem Grid.numerator : A^3 ∣ 8*n^2*g^3 := by
  apply (r.base.pow_left (m:=3) |>.pow_right (n:=6)).dvd_of_dvd_mul_right
  refine ⟨g*(9*n*h*M^2*k^2+(11*n*h^3-8*A^3)*g^2)-3*k*disc n h A M g k*W,?_⟩
  have e := r.sub
  unfold beta at e
  linear_combination -e

theorem Grid.denominator : k ∣ beta (A^3) (n*h^3) := by
  apply (r.cop.symm.pow_right (n:=3)).dvd_of_dvd_mul_right
  refine ⟨3*A^3*disc n h A M g k*W-9*g*A^3*n*h*M^2*k,?_⟩
  linear_combination r.sub

theorem Grid.kM : k^2 ∣ 1536*M := by
  have p : k^2 ∣ 3*M*h^2 := by
    apply (r.cop.symm.pow_left (m:=2) |>.pow_right (n:=2)).dvd_of_dvd_mul_right
    exact ⟨4*(n*h^3-A^3)-M^3,by linear_combination r.source⟩
  obtain ⟨x,hx⟩ := p
  obtain ⟨y,hy⟩ := r.denominator
  unfold beta at hy
  have e : 8*A^6=h*(11*A^3*n*h^2-8*n^2*h^5)-k*y := by
    linear_combination -hy
  let L := 11*A^3*n*h^2-8*n^2*h^5
  have ez : 8*A^6 + k*y = h*L := by unfold L;linarith only [e]
  obtain ⟨u,v,hu⟩ := (r.base.pow_left (m:=6)).symm
  let R := 8*u+v*L
  let T := v*y
  have hr : 8+k*T=h*R := by
    unfold R T
    linear_combination v*ez-8*hu
  have hk : 3*M*(8+k*T)^2=k^2*x*R^2 := by
    rw [hr]
    linear_combination R^2*hx
  refine ⟨x*R^2*(8-2*k*T)+3*M*(24*T^2+2*k*T^3),?_⟩
  linear_combination (8-2*k*T)*hk

#print axioms Grid.kM

end Return
end ThreeCubesResearch.NormPell.Trip
