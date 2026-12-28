import Dec27IDTraceCycle

/-! A primitive direction on the trace-zero plane imposes a second,
    linear divisibility on any integral norm multiplier. -/
namespace ThreeCubesResearch.IDTraceNorm

def q (x y : ℤ) := x^2+x*y+y^2
def m (a b : ℤ) := a^2-a*b+b^2
def A (a b x y : ℤ) := a*x+b*y
def B (a b x y : ℤ) := a*y-b*(x+y)
def L (a b x y : ℤ) := (a^2-2*a*b)*x+(b^2-2*a*b)*y

variable {x y a b h c t : ℤ}

theorem norm (a b x y : ℤ) :
    q (A a b x y) (B a b x y)=m a b*q x y := by unfold q A B m; ring

theorem prime_left (p : IsCoprime x y) : IsCoprime (q x y) x := by
  have h : IsCoprime x (q x y) := by
    rw [show q x y = y^2+x*(x+y) by unfold q; ring]
    exact p.pow_right.add_mul_left_right _
  exact h.symm

theorem linear (p : IsCoprime x y)
    (f : q x y ∣ c*(h^3*(A a b x y)^3-x^3)) :
    q x y ∣ c*(h^3*(m a b)^2*A a b x y - L a b x y) := by
  let W := (a-b)*x-b*y
  have h₁ : A a b x y*W=m a b*x^2-b^2*q x y := by
    dsimp [A,W,m,q]
    ring
  have h₂ : W^2=x*L a b x y+b^2*q x y := by
    dsimp [W,L,q]
    ring
  obtain ⟨u,hu⟩ := f
  apply ((prime_left p).pow_right (n := 4)).dvd_of_dvd_mul_left
  refine ⟨W^2*u+c*b^2*(h^3*A a b x y*(2*m a b*x^2-b^2*q x y)+x^3), ?_⟩
  linear_combination W^2*hu-c*h^3*A a b x y*(A a b x y*W+m a b*x^2-b^2*q x y)*h₁+
    c*x^3*h₂

def aligned (h c t a b x y : ℤ) : Prop :=
    2*h*t*(h^2*m a b-1)*q x y =
      c*(h^3*A a b x y*B a b x y*(A a b x y+B a b x y)-x*y*(x+y))

theorem aligned.linear_dvd (e : aligned h c t a b x y) (p : IsCoprime x y) :
    q x y∣c*(h^3*(m a b)^2*A a b x y-L a b x y) := by
  apply linear p
  unfold aligned at e
  refine ⟨c*(h^3*A a b x y*m a b-x)-2*h*t*(h^2*m a b-1),?_⟩
  have i : (A a b x y)^3+A a b x y*B a b x y*(A a b x y+B a b x y)
      = A a b x y*(m a b*q x y) := by rw [←norm]; unfold q; ring
  have j : x^3+x*y*(x+y)=x*q x y := by unfold q; ring
  linear_combination e+c*h^3*i-c*j

theorem aligned.transfer (e : aligned h c t a b x y) :
    F (h*t+c*x) (h*t+c*y) (h*t-c*(x+y)) =
      h^3 * F (t+c*A a b x y) (t+c*B a b x y) (t-c*(A a b x y+B a b x y)) := by
  have g := norm a b x y
  unfold aligned at e
  unfold q at e g
  unfold F
  linear_combination -3*c^2*e-6*h^3*t*c^2*g

#print axioms aligned.linear_dvd
#print axioms aligned.transfer
end ThreeCubesResearch.IDTraceNorm
