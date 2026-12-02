import Mathlib.Tactic
import Mathlib.RingTheory.Coprime.Lemmas

/-! A uniform divisor bound on every integral tangent endpoint of a rational three-cube source. -/
namespace ThreeCubesResearch.CubicTangentDivisor

private def quad (a b c u v : ℤ) := a*u^2+b*u*v+c*v^2
private def cub (d e f g u v : ℤ) := d*u^3+e*u^2*v+f*u*v^2+g*v^3
private def res (a b c d e f g : ℤ) :=
  a^3*g^2-a^2*b*f*g-2*a^2*c*e*g+a^2*c*f^2+a*b^2*e*g+3*a*b*c*d*g-a*b*c*e*f-
  2*a*c^2*d*f+a*c^2*e^2-b^3*d*g+b^2*c*d*f-b*c^2*d*e+c^3*d^2

private theorem bezout (a b c d e f g u v : ℤ) : ∃ l k : ℤ,
    res a b c d e f g*u^4 = quad a b c u v*l + cub d e f g u v*k := by
  let t := a*c*g-b^2*g+b*c*f-c^2*e
  refine ⟨(a^2*g^2-a*b*f*g-2*a*c*e*g+a*c*f^2+b^2*e*g+b*c*d*g-b*c*e*f-c^2*d*f+c^2*e^2)*u^2+
    (-a*b*g^2+b^2*f*g-b*c*f^2-c^2*d*g+c^2*e*f)*u*v-g*t*v^2,
    (2*a*b*c*g-a*c^2*f-b^3*g+b^2*c*f-b*c^2*e+c^3*d)*u+c*t*v, ?_⟩
  dsimp [res,quad,cub,t]
  ring

private theorem divisor (a b c d e f g u v m : ℤ) (prim : IsCoprime u v)
    (hyp : cub d e f g u v ∣ m*quad a b c u v) :
    cub d e f g u v ∣ m*res a b c d e f g := by
  obtain ⟨i,j,hij⟩ := (prim.pow : IsCoprime (u^4) (v^4))
  obtain ⟨k,hk⟩ := hyp
  obtain ⟨l₁,k₁,h₁⟩ := bezout a b c d e f g u v
  obtain ⟨l₂,k₂,h₂'⟩ := bezout c b a g f e d v u
  have h₂ : res a b c d e f g*v^4 = quad a b c u v*l₂ + cub d e f g u v*k₂ := by
    convert h₂' using 1 <;> dsimp [res,quad,cub] <;> ring
  refine ⟨i*(l₁*k+m*k₁)+j*(l₂*k+m*k₂),?_⟩
  linear_combination -m*res a b c d e f g*hij + i*m*h₁ + j*m*h₂ + (i*l₁+j*l₂)*hk

def directionCube (A B C u v : ℤ) :=
  (B^2*u+C^2*v)^3+(-A^2*u)^3+(-A^2*v)^3
def polar (A B C u v : ℤ) :=
  A*(B^2*u+C^2*v)^2+B*(-A^2*u)^2+C*(-A^2*v)^2
def bound (A B C : ℤ) := 3*A^14*(A^3+B^3+C^3)^2*(A^3+B^3)*(A^3+C^3)*(B^3+C^3)

theorem endpoint_divisor (A B C D u v y z : ℤ) (prim : IsCoprime u v)
    (hy : D*directionCube A B C u v*y = B*directionCube A B C u v+
      3*polar A B C u v*A^2*u)
    (hz : D*directionCube A B C u v*z = C*directionCube A B C u v+
      3*polar A B C u v*A^2*v) :
    directionCube A B C u v ∣ bound A B C := by
  have hf : directionCube A B C u v =
      cub (B^6-A^6) (3*B^4*C^2) (3*B^2*C^4) (C^6-A^6) u v := by
    dsimp [cub,directionCube]; ring
  have hh : polar A B C u v =
      quad (A*B^4+B*A^4) (2*A*B^2*C^2) (A*C^4+C*A^4) u v := by
    dsimp [quad,polar]; ring
  have hm : directionCube A B C u v ∣ 3*A^2*polar A B C u v := by
    obtain ⟨i,j,hij⟩ := prim
    refine ⟨i*(D*y-B)+j*(D*z-C),?_⟩
    linear_combination -(3*A^2*polar A B C u v)*hij-i*hy-j*hz
  rw [hf,hh] at hm
  have factored : bound A B C = 3*A^2*res (A*B^4+B*A^4) (2*A*B^2*C^2)
      (A*C^4+C*A^4) (B^6-A^6) (3*B^4*C^2) (3*B^2*C^4) (C^6-A^6) := by
    dsimp [bound,res]; ring
  rw [hf,factored]
  exact divisor _ _ _ _ _ _ _ _ _ _ prim hm

theorem cubic_discriminant (A B C : ℤ) :
    let d := B^6-A^6
    let e := 3*B^4*C^2
    let f := 3*B^2*C^4
    let g := C^6-A^6
    e^2*f^2-4*d*f^3-4*e^3*g-27*d^2*g^2+18*d*e*f*g =
      27*A^12*(A^3+B^3+C^3)*(-A^3+B^3+C^3)*(A^3-B^3+C^3)*(A^3+B^3-C^3) := by
  dsimp; ring

/-- A tangent endpoint with integral coordinates gives an actual integer representation. -/
theorem integral_endpoint {A B C D n l m r x y z : ℤ}
    (source : A^3+B^3+C^3=n*D^3)
    (tangent : A^2*l+B^2*m+C^2*r=0)
    (dne : D≠0) (fne : l^3+m^3+r^3≠0)
    (hx : D*(l^3+m^3+r^3)*x=A*(l^3+m^3+r^3)-3*(A*l^2+B*m^2+C*r^2)*l)
    (hy : D*(l^3+m^3+r^3)*y=B*(l^3+m^3+r^3)-3*(A*l^2+B*m^2+C*r^2)*m)
    (hz : D*(l^3+m^3+r^3)*z=C*(l^3+m^3+r^3)-3*(A*l^2+B*m^2+C*r^2)*r) :
    x^3+y^3+z^3=n := by
  let F := l^3+m^3+r^3
  let H := A*l^2+B*m^2+C*r^2
  have iden : (A*F-3*H*l)^3+(B*F-3*H*m)^3+(C*F-3*H*r)^3 =
      n*(D*F)^3 := by
    dsimp [F,H]
    linear_combination (l^3+m^3+r^3)^3*source -
      9*(l^3+m^3+r^3)^2*(A*l^2+B*m^2+C*r^2)*tangent
  change D*F*x=A*F-3*H*l at hx
  change D*F*y=B*F-3*H*m at hy
  change D*F*z=C*F-3*H*r at hz
  rw [←hx, ←hy, ←hz] at iden
  have nz : (D*F)^3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero dne fne)
  apply mul_left_cancel₀ nz
  linear_combination iden

/-- Over the residue field, a tangent direction away from infinity at an ordinary boundary point
    has nonzero quadratic coefficient. The argument is valid in every characteristic apart from
    the separately needed factor of three. -/
theorem ordinary_boundary {K : Type*} [Field K] {a b l delta : K}
    (level : a^3+b^3+1=0) (tangent : a^2*l+b^2*delta=0)
    (hb : b≠0) (hd : delta≠0) : a*l^2+b*delta^2≠0 := by
  intro h
  apply (mul_ne_zero hb (pow_ne_zero 2 hd))
  linear_combination (a^2*l-b^2*delta)*tangent + b*delta^2*level - a^3*h

#print axioms integral_endpoint
#print axioms ordinary_boundary
#print axioms endpoint_divisor
#print axioms cubic_discriminant
end ThreeCubesResearch.CubicTangentDivisor
