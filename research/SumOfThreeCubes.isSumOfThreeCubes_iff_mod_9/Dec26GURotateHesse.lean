import Dec26GURotateSecant
import Mathlib.RingTheory.Coprime.Lemmas

/-! A homogeneous version of the rotated secant. One exact divisibility
suffices on a primitive Hesse cubic. -/
namespace ThreeCubesResearch.GURotateSecant.Hesse
open SumOfThreeCubes

def H (a b c t : ℤ) := 2*a^2+9*b*c*t
def E (n a b c t : ℤ) := n*c^3+a*H a b c t-b^3
def J (n a b c t : ℤ) :=
  3*b^2*t^2*H a b c t-a*n*c*(a^2+6*b*c*t)-n^2*c^4
def A (n a b c : ℤ) := a*n*(n*c^3+b^3)
def R (a b c t : ℤ) := a^2+3*b*c*t
def U (n a b c t : ℤ) := a*b*c*t+n*c^3
def T (n a b c t : ℤ) := 2*a*n*c^2-2*b*t*H a b c t

variable {n a b c t s : ℤ}

theorem scale (n a b c t : ℤ) :
    W (n*c^3) a (3*b*c*t)=3*c^2*J n a b c t := by
  unfold W J H
  ring

private theorem regular (e : E n a b c t=0) (ab : IsCoprime a b) (ob : IsCoprime 2 b) :
    IsCoprime (J n a b c t) b := by
  have u : b∣c^2*J n a b c t+2*a^6 := by
    refine ⟨3*b*c^2*t^2*H a b c t + 3*a*c*t*n*c^3 - 9*a^4*c*t +
      a^3*b^2-n*c^3*b^2,?_⟩
    unfold E J H at *
    linear_combination (-n*c^3+a^3)*e
  obtain ⟨v,ev⟩ := u
  obtain ⟨x,y,xy⟩ := ob.mul_left (show IsCoprime (a^6) b from ab.pow_left)
  exact ⟨-x*c^2,y+x*v,by linear_combination xy-x*ev⟩

private theorem third (e : E n a b c t=0) (hs : J n a b c t*s=A n a b c)
    (j : IsCoprime (J n a b c t) b) : b^2∣n*c^2-R a b c t*s := by
  apply (show IsCoprime (b^2) (J n a b c t) from j.symm.pow_left).dvd_of_dvd_mul_left
  refine ⟨n*(3*c^2*t^2*H a b c t-b*(n*c^3+a*R a b c t)),?_⟩
  unfold E J A R H at *
  linear_combination -n^2*c^3*e-(a^2+3*b*c*t)*hs

private theorem difference (e : E n a b c t=0) (hs : J n a b c t*s=A n a b c)
    (j : IsCoprime (J n a b c t) b) : b^3∣U n a b c t*s+T n a b c t := by
  apply (show IsCoprime (b^3) (J n a b c t) from j.symm.pow_left).dvd_of_dvd_mul_left
  refine ⟨a^2*(3*b*c*n*t-108*b*c*t^4)+a*(-12*b^3*t^3+12*c^3*n*t^3)+
    18*b^2*c^2*n*t^2-486*b^2*c^2*t^5,?_⟩
  unfold E U T A J H at *
  linear_combination (2*a^2*b*c*n*t+a*(-12*b^3*t^3-c^3*n^2)+18*b^2*c^2*n*t^2)*e+
    (a*b*c*t+n*c^3)*hs

theorem point (e : E n a b c t=0) (ab : IsCoprime a b) (ob : IsCoprime 2 b)
    (nc : c≠0) (d : J n a b c t ∣ A n a b c) : IsSumOfThreeCubes n := by
  obtain ⟨s,hs⟩ := d
  have j := regular e ab ob
  obtain ⟨z,hz⟩ := third e hs.symm j
  obtain ⟨l,hl⟩ := difference e hs.symm j
  have odd := (show IsCoprime 2 (b^3) from ob.pow_right)
  have parity : 2∣l-s := by
    apply odd.dvd_of_dvd_mul_left
    refine ⟨a*n*c^2-b*t*H a b c t-(a^3+4*a*b*c*t)*s,?_⟩
    unfold E U T H at *
    linear_combination s*e-hl
  obtain ⟨y,hy⟩ := parity
  have nz : b≠0 := by
    rintro rfl
    obtain ⟨i,j,h⟩ := ob
    omega
  have lev : b^3=V (n*c^3) a (3*b*c*t) := by
    unfold V
    unfold E H at e
    linear_combination -e
  have h₁ : W (n*c^3) a (3*b*c*t)*(c*s)=3*a*(n*c^3)*(n*c^3+b^3) := by
    rw [scale]
    unfold A at hs
    linear_combination -3*c^3*hs
  have h₂ : b^2*(c*z)=n*c^3-B a (3*b*c*t)*(c*s) := by
    unfold B
    unfold R at hz
    linear_combination -c*hz
  have h₃ : 3*b^3*(c*l)=Q (n*c^3) a (3*b*c*t)*(c*s)+P (n*c^3) a (3*b*c*t) := by
    unfold Q P
    unfold U T H at hl
    linear_combination -3*c*hl
  have eq := level nz lev h₁ h₂ h₃
  rw [show l=s+2*y by omega] at eq
  refine ⟨s+y,-y,z,?_⟩
  apply mul_left_cancel₀ (show 4*c^3≠0 by positivity)
  linear_combination -eq

#print axioms scale
#print axioms point
end ThreeCubesResearch.GURotateSecant.Hesse
