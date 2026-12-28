import Mathlib

/-! Integral Eisenstein triples whose first pair sum is rational. -/
namespace ThreeCubesResearch.IDEisenPair

/-- Coefficients of the cube in the basis 1,ρ with ρ²=ρ−1,
    dropping a factor three from the second one. -/
def realCube (a b : ℤ) := a^3-3*a*b^2-b^3
def imagCube (a b : ℤ) := a*b*(a+b)

structure Row (n m s p d w : ℤ) : Prop where
  conic : 4*p*s*d+m*(w^2-m^2)=0
  level : 8*n=2*s^3+6*s*d^2-18*s*p^2+w^3-9*m^2*w

variable {n m s p d w : ℤ}

theorem source (a b c : ℤ)
    (hr : n=realCube a p+realCube b (-p)+realCube c m)
    (hi : imagCube a p+imagCube b (-p)+imagCube c m=0) :
    Row n m (a+b) p (a-b+p) (2*c+m) := by
  unfold realCube at hr
  unfold imagCube at hi
  constructor
  · linear_combination 4*hi
  · linear_combination 8*hr-12*hi

/-- When the last coefficient divides the other coefficient, the
    residual point is integral with these explicit coordinates. -/
theorem residual {a b c k : ℤ}
    (hr : n=realCube a (k*m)+realCube b (-k*m)+realCube c m)
    (hi : imagCube a (k*m)+imagCube b (-k*m)+imagCube c m=0)
    (hm : m≠0) :
    let v := 3*k^2*(a+b)+3*c+m
    (a-k*v)^3+(b+k*v)^3+(c-v)^3=n := by
  dsimp
  unfold realCube at hr
  unfold imagCube at hi
  apply mul_left_cancel₀ hm
  linear_combination -m*hr-3*(3*k^2*(a+b)+3*c+m)*hi

theorem Row.first (h : Row n m s p d w) : s∣8*m*(n+m^2*w) := by
  refine ⟨2*m*s^2+6*m*d^2-18*m*p^2-4*w*p*d,?_⟩
  linear_combination m*h.level+w*h.conic

theorem Row.divisor (h : Row n m s p d w) : s∣64*m*(n^2-m^6) := by
  obtain ⟨a,ha⟩ := h.first
  refine ⟨8*(n-m^2*w)*a-256*m^4*p*d,?_⟩
  linear_combination 8*(n-m^2*w)*ha+64*m^4*h.conic

def quartic (n m s k w H J : ℤ) :=
  16*k^2*s^4+8*k^2*s*w^3+H*m^2*w^4+
    J*k^4*s^2-72*k^2*m^2*s*w-2*H*m^4*w^2+H*m^6-64*k^2*s*n

theorem Row.quartic_d (h : Row n m s p d w) : quartic n m s d w (-9) 48=0 := by
  unfold quartic
  linear_combination -8*s*d^2*h.level+9*(4*p*s*d-m*(w^2-m^2))*h.conic

theorem Row.quartic_p (h : Row n m s p d w) : quartic n m s p w 3 (-144)=0 := by
  unfold quartic
  linear_combination -8*s*p^2*h.level-3*(4*p*s*d-m*(w^2-m^2))*h.conic

theorem Row.square (h : Row n m s p d w) :
    ∃ B : ℤ, B^2=(2*w^3+9*m^2*w+4*(s^3-4*n))^2+
      27*m^2*(m^2*w^2+4*m^4-8*(s^3-4*n)*w) := by
  refine ⟨72*s*p^2-2*(w^3-9*m^2*w+2*(s^3-4*n)),?_⟩
  have hq := h.quartic_p
  unfold quartic at hq
  linear_combination -36*hq

theorem Row.doubleRoot (h : Row n m s p d w) (hp : p^2=m^2) (hm : m≠0) :
    let u := w+2*s
    64*s*n = 24*s^2*(u^2-m^2)-16*s*u*(3*m^2+u^2)+3*(u^2-m^2)^2 := by
  dsimp
  have hq := h.quartic_p
  unfold quartic at hq
  rw [hp, show p^4=(m^2)^2 by rw [←hp]; ring] at hq
  apply mul_left_cancel₀ (pow_ne_zero 2 hm)
  linear_combination -hq

#print axioms source
#print axioms residual
#print axioms Row.first
#print axioms Row.divisor
#print axioms Row.quartic_d
#print axioms Row.quartic_p
#print axioms Row.square
#print axioms Row.doubleRoot

end ThreeCubesResearch.IDEisenPair
