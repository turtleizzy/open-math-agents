import CubicGapPell

/-! An integral line in each of a collection of ruled quadrics, and
its image after applying an arbitrary positive Pell solution. -/
namespace ThreeCubesResearch.CubicReturn.Line

def A (a : ℤ) := 4*a^6-1
def B (a : ℤ) := a^6-1
def q (a s d r : ℤ) := 3*d^2-A a*s^2+12*a^4*s*r-12*a^2*r^2
def Y (a s r : ℤ) := A a*s-6*a^4*r
def c (a k v : ℤ) := 1+A a*k-3*a^3*v
def h (a k v : ℤ) := 6*a*(v-a^3*k)
def axis (a u k v r : ℤ) := c a k v*u+h a k v*r
def diff (a u k v r : ℤ) := v*Y a u r+(1+A a*k)*(2*a*r-a^3*u)

variable {a s d r u k v : ℤ}

theorem level (x y : ℤ) (hs : 2*x=s+d) (hd : 2*y=s-d) :
    4*(x^3+y^3+(r-a^2*s)^3) = 4*r^3+s*q a s d r := by
  unfold q A
  apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
  linear_combination ((2*x)^2+2*x*(s+d)+(s+d)^2)*hs
    + ((2*y)^2+2*y*(s-d)+(s-d)^2)*hd

theorem line (a u r : ℤ) :
    q a u (2*a*r-a^3*u) r = -(B a)*u^2 := by
  unfold q A B
  ring

theorem norm (a s d r : ℤ) :
    (Y a s r)^2-3*A a*d^2= -A a*q a s d r - 12*a^2*B a*r^2 := by
  unfold Y q A B
  ring

theorem move_y (a u k v r : ℤ) :
    Y a (axis a u k v r) r=(1+A a*k)*Y a u r+3*A a*v*(2*a*r-a^3*u) := by
  unfold Y axis c h
  ring

theorem move (ha : 0<A a) (e : (1+A a*k)^2-3*A a*v^2=1) :
    q a (axis a u k v r) (diff a u k v r) r= -(B a)*u^2 := by
  have l := norm a u (2*a*r-a^3*u) r
  have b := norm a (axis a u k v r) (diff a u k v r) r
  rw [move_y] at b
  rw [line] at l
  unfold diff at b ⊢
  apply mul_left_cancel₀ ha.ne'
  linear_combination b-l-((Y a u r)^2-3*A a*(2*a*r-a^3*u)^2)*e

theorem coeff_pos (ha : 10 ≤ a) (hk : 0<k) (hv : 0<v)
    (e : (1+A a*k)^2-3*A a*v^2=1) : 0<c a k v ∧ k≤h a k v := by
  have a3 : 8≤a^3 := by
    calc 8=(2:ℤ)^3 := by decide
         _ ≤ a^3 := by gcongr; omega
  have a6 : 64≤a^6 := by
    calc 64=(8:ℤ)^2 := by decide
         _ ≤ (a^3)^2 := by gcongr
         _ = a^6 := by ring
  have pa : 0<A a := by unfold A; omega
  have pb : 0<B a := by unfold B; omega
  constructor
  · unfold c
    have w : 0<(1+A a*k)^2-(3*a^3*v)^2 := by
      rw [show (1+A a*k)^2-(3*a^3*v)^2 = 1+3*B a*v^2 by
        unfold A at e
        unfold A B
        linear_combination e]
      positivity
    have h₁ : 0<1+A a*k := by positivity
    have h₂ : 0<3*a^3*v := by positivity
    nlinarith
  have p : 3*v^2=A a*k^2+2*k := by
    apply mul_left_cancel₀ pa.ne'
    linear_combination -e
  have hi : 3*(a^3+1)^2≤A a := by unfold A; nlinarith [sq_nonneg (a^3-8)]
  have j : 3*((a^3+1)*k)^2<3*v^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg k),p,hk]
  have t : k≤v-a^3*k := by
    have h₃ : 0<(a^3+1)*k := by positivity
    nlinarith only [j,hv,h₃]
  unfold h
  nlinarith only [mul_le_mul_of_nonneg_left t (show 0≤6*a by omega),
    mul_le_mul_of_nonneg_right (show 1≤6*a by omega) hk.le]

#print axioms move
#print axioms coeff_pos
end ThreeCubesResearch.CubicReturn.Line
