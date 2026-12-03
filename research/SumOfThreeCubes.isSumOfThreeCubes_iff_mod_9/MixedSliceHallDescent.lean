import HardQuadraticSecant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A divisor-square certificate for a chord with coprime input denominators.
The companion point is calculated from the mixed mark's two cleared
numerators. Neither input formula refers to the integral third point. -/
namespace ThreeCubesResearch.MixedSliceHallDescent

open HardQuadraticSecant (Mark On Aligned)

variable {K : Type*} [CommRing K]

def level (a m t : K) : K := m^3+2*a^3-18*a*(m*t)^2
def d (a u : K) : K := a^2+3*u^2
def e (a m u : K) : K := 2*a*d a u-m^3
def left (a u : K) : K := a^3-3*a^2*u-9*a*u^2+3*u^3
def right (a u : K) : K := a^3+3*a^2*u-9*a*u^2-3*u^3

def mixed (a m t : K) : Mark K :=
  let u := m*t
  ⟨left a u,right a u,m*d a u,d a u⟩

def companion (a m t : K) : Mark K :=
  let u := m*t
  ⟨2*a*(right a u+m^3),2*a*(left a u+m^3),
    m*(-4*a^3+12*a*u^2-m^3),e a m u⟩

def endpoint (a m t : K) : Mark K :=
  ⟨a-3*m*t+48*a*t^3,a+3*m*t-48*a*t^3,m-24*a*t^2,1⟩

theorem mixed_on (a m t : K) : On (level a m t) (mixed a m t) := by
  unfold On level mixed left right d
  ring

theorem companion_on (a m t : K) : On (level a m t) (companion a m t) := by
  unfold On level companion left right e d
  ring

theorem endpoint_on (a m t : K) : On (level a m t) (endpoint a m t) := by
  unfold On level endpoint
  ring

theorem chord (a m t : K) :
    Aligned (mixed a m t) (companion a m t) (endpoint a m t) := by
  unfold Aligned mixed companion endpoint left right e d
  exact ⟨by ring,by ring,by ring⟩

theorem coprime_denominators {a m : K} (t : K) (h : IsCoprime a m) :
    IsCoprime (mixed a m t).den (companion a m t).den := by
  have hp : IsCoprime (a^2) m := h.pow_left
  obtain ⟨x,y,hxy⟩ := hp
  have hdm : IsCoprime (d a (m*t)) m := by
    refine ⟨x,y-3*x*m*t^2,?_⟩
    unfold d
    linear_combination hxy
  obtain ⟨r,s,hrs⟩ := (show IsCoprime (d a (m*t)) (m^3) from hdm.pow_right)
  change IsCoprime (d a (m*t)) (2*a*d a (m*t)-m^3)
  exact ⟨r+2*a*s,-s,by linear_combination hrs⟩

/-- The square remainder for an integer candidate divisor 2a. -/
theorem from_divisor_square {n m a t : ℤ}
    (h : n-m^3=2*a*(a^2-9*(m*t)^2)) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  refine ⟨(endpoint a m t).x,(endpoint a m t).y,(endpoint a m t).z,?_⟩
  have he := endpoint_on a m t
  change (endpoint a m t).x^3+(endpoint a m t).y^3+(endpoint a m t).z^3=
    level a m t*1^3 at he
  unfold level at he
  linear_combination he - h

theorem fixed_plane (a m t : K) :
    (endpoint a m t).x-(endpoint a m t).y+
      24*t^3*((endpoint a m t).x+(endpoint a m t).y)+6*t*(endpoint a m t).z=0 := by
  unfold endpoint
  ring

theorem mixed_sum (a m t : K) :
    (mixed a m t).x + (mixed a m t).y + 6*a*(mixed a m t).den=8*a^3 := by
  unfold mixed left right d
  ring

theorem companion_residual (a m t : K) :
    (companion a m t).z-2*m*(companion a m t).den=m*(m^3-8*a^3) := by
  unfold companion e d
  ring

theorem quadratic_denominators (v : ℤ) :
    (mixed 1 1 v).den=3*v^2+1 ∧ (companion 1 1 v).den=6*v^2+1 ∧
      (mixed 1 1 v).x+(mixed 1 1 v).y+6*(mixed 1 1 v).den=8 ∧
      (companion 1 1 v).z-2*(companion 1 1 v).den= -7 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold mixed d
    ring
  · unfold companion e d
    ring
  · simpa using mixed_sum (1:ℤ) 1 v
  · simpa using companion_residual (1:ℤ) 1 v

/-- When t=1 this Bezout certificate bounds all cancellation in the
third coordinate of the second input on primitive parameter pairs. -/
theorem binary_support (a m : K) :
    (-47*m^3+2*a*m^2+16*a^2*m+378*a^3)*e a m m+
      (-47*m^2+284*a*m+4*a^2)*m*(m^3-8*a^3)=756*a^6 := by
  unfold e d
  ring

/-- The norm of the supplied mixed numerator pair recovers its denominator. -/
theorem intrinsic_norm (a u : K) :
    (left a u)^2-(left a u)*(right a u)+(right a u)^2=(d a u)^3 := by
  unfold left right d
  ring

theorem universal_discriminant (x y : K) :
    let h := x^2-x*y+y^2
    108*h^3-27*(x^3+y^3)^2=(9*h*(x-y))^2 := by
  dsimp
  ring

theorem resolvent (a u w : K) :
    w^3-3*(d a u)*w-2*a*(a^2-9*u^2)=
      (w-2*a)*(w+a-3*u)*(w+a+3*u) := by
  unfold d
  ring

/-- Vieta recovers the original level and norm from the root data. -/
theorem recover {a u D h r s w : ℚ} (hr : r=2*a) (hδ : s-w=6*u)
    (h₁ : r+s+w=0) (h₂ : r*s+s*w+w*r= -3*h) (h₃ : r*s*w=D) :
    h=d a u ∧ D=2*a*(a^2-9*u^2) := by
  have hs : s= -a+3*u := by linarith
  have hw : w= -a-3*u := by linarith
  subst r s w
  unfold d
  exact ⟨by linear_combination h₂/3,by linear_combination -h₃⟩

/-- The sum and quadratic norm determine the unordered pair over Q. -/
theorem pair_unique {x y X Y : ℚ} (h : x+y=X+Y)
    (g : x^2-x*y+y^2=X^2-X*Y+Y^2) :
    (x=X ∧ y=Y) ∨ (x=Y ∧ y=X) := by
  have fac : (x-X)*(x-Y)=0 := by
    linear_combination (g+(-X-Y+2*x-y)*h)/3
  rcases mul_eq_zero.mp fac with v|v
  · left
    exact ⟨by linarith,by linarith⟩
  · right
    exact ⟨by linarith,by linarith⟩

theorem hard_sample :
    let P : Mark ℤ := ⟨37,-323,49,49⟩
    let Q : Mark ℤ := ⟨-644,76,187,97⟩
    let R : Mark ℤ := ⟨3061,-3059,-383,1⟩
    On (-285) P ∧ On (-285) Q ∧ On (-285) R ∧ Aligned P Q R ∧
      IsCoprime P.den Q.den := by
  dsimp [On,Aligned]
  exact ⟨by norm_num,by norm_num,by norm_num,⟨by norm_num,by norm_num,by norm_num⟩,
    2,-1,by norm_num⟩

end ThreeCubesResearch.MixedSliceHallDescent
