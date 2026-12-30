import Dec30NXToric

/-! Two shared linear factors suffice for this family of quartic maps to the toric cubic. -/
namespace ThreeCubesResearch.VT

open NX.Toric

set_option maxHeartbeats 1700000

structure Chart (n : ℤ) where
  a : ℤ
  b : ℤ
  s : ℤ
  l : ℤ
  k : ℤ
  level : n ≠ 0
  gap : a-b=4*n*s
  root : n*l=2*s*(2*a+b)
  scale : n*k^3=4*s^2*(8*a+b)
  turn : 4*s ∣ l^2
  mult : k ∣ l
  back : k ∣ 4*s
  base : IsCoprime n b
  big : 1 < |b|
  large : 1 < |k|

namespace Chart

variable {n : ℤ} (p : Chart n)

def P (U V : ℤ) := n*U-p.a*p.b*V
def W (U V : ℤ) := U+4*p.s*p.a*V
def Q (U V : ℤ) := U^2-2*p.s*p.b*U*V+p.l*p.a*p.b*V^2
def A (U V : ℤ) := p.P U V * U^3
def B (U V : ℤ) := p.b^2 * V * (p.W U V)^3
def C (U V : ℤ) := p.k^3*p.b*(p.P U V)^2*V^2
def D (U V : ℤ) := p.k*p.b*p.P U V*V*U*p.W U V

def disc := (p.s*p.b)^2-p.l*p.a*p.b
def shift (x V : ℤ) := x+p.s*p.b*V

theorem linear (U V : ℤ) : n*p.W U V-p.P U V=p.a^2*V := by
  unfold W P
  linear_combination -p.a*V*p.gap

theorem norm (x V : ℤ) : p.Q (p.shift x V) V = x^2-p.disc*V^2 := by
  unfold Q shift disc
  ring

private theorem quartic (n a b s l k U V : ℤ)
    (gap : a-b=4*n*s) (root : n*l=2*s*(2*a+b)) (scale : n*k^3=4*s^2*(8*a+b)) :
    n*((n*U-a*b*V)*U^3+b^2*V*(U+4*s*a*V)^3+
      k^3*b*(n*U-a*b*V)^2*V^2) =
    (n*(U^2-2*s*b*U*V+l*a*b*V^2))^2 := by
  rw [show n*(U^2-2*s*b*U*V+l*a*b*V^2)=
      n*U^2-2*n*s*b*U*V+2*s*(2*a+b)*a*b*V^2 by
    linear_combination a*b*V^2*root]
  rw [show n*((n*U-a*b*V)*U^3+b^2*V*(U+4*s*a*V)^3+
      k^3*b*(n*U-a*b*V)^2*V^2)=
      n*((n*U-a*b*V)*U^3+b^2*V*(U+4*s*a*V)^3)+
      4*s^2*(8*a+b)*b*(n*U-a*b*V)^2*V^2 by
    linear_combination b*(n*U-a*b*V)^2*V^2*scale]
  rw [show a=b+4*n*s by linarith]
  ring

theorem row (U V : ℤ) : Row (n*(p.Q U V)^2) (p.A U V) (p.B U V) (p.C U V)
    (p.D U V) := by
  constructor
  · apply mul_left_cancel₀ p.level
    have h := quartic _ _ _ _ _ _ U V p.gap p.root p.scale
    unfold A B C P W Q
    linear_combination h
  unfold A B C D
  ring

theorem pell_row {x V : ℤ} (sol : x^2-p.disc*V^2=1) :
    Row n (p.A (p.shift x V) V) (p.B (p.shift x V) V) (p.C (p.shift x V) V)
      (p.D (p.shift x V) V) := by
  simpa only [p.norm,sol,one_pow,mul_one] using p.row (p.shift x V) V

#print axioms row
#print axioms pell_row

end Chart

end ThreeCubesResearch.VT
