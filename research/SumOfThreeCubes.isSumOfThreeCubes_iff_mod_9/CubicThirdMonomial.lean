import Mathlib.Tactic

/-! The two Picard quotients for a cubic monomial third coordinate,
and the elliptic parameter for reducibility of the degree-nine polynomial. -/

namespace ThreeCubesResearch.CubicThirdMonomial

variable {K : Type*} [Field K]

theorem quotients (a c n t v : K) (value : v^3=n-(a*t^3+c)^3) :
    let u:=a*t^3+c
    a*(t*v)^3=(u-c)*(n-u^3) ∧ a^2*(t^2*v)^3=(u-c)^2*(n-u^3) := by
  dsimp only
  constructor
  · linear_combination a*t^3*value
  · linear_combination a^2*t^6*value

theorem reciprocal (a c n u w : K) (uc : u≠c) (h : a^2*w^3=(u-c)^2*(n-u^3)) :
    let x:=(u-c)⁻¹
    a^2*(w*x^2)^3=x*(n*x^3-(1+c*x)^3) := by
  dsimp only
  field_simp [sub_ne_zero.mpr uc];linear_combination h

/-- These are the coefficients of the three rotated factors, written without
adjoining a primitive cube root to K. -/
theorem norm_cubic (B C D t : K) :
    let X:=t^3+D
    let Y:=C*t
    let Z:=B*t^2
    X^3+Y^3+Z^3-3*X*Y*Z=t^9+(3*D+B^3-3*B*C)*t^6+
      (3*D^2+C^3-3*B*C*D)*t^3+D^3 := by dsimp only;ring

theorem rotations (B C D t w : K) (hw : w^2+w+1=0) :
    (t^3+B*t^2+C*t+D)*(t^3+B*w^2*t^2+C*w*t+D)*(t^3+B*w*t^2+C*w^2*t+D)=
      t^9+(3*D+B^3-3*B*C)*t^6+(3*D^2+C^3-3*B*C*D)*t^3+D^3 := by
  let A:=t^3+D
  let U:=C*t
  let V:=B*t^2
  have e : (A+U+V)*(A+w*U+w^2*V)*(A+w^2*U+w*V)=A^3+U^3+V^3-3*A*U*V := by
    linear_combination (A+U+V)*(A*U+A*V+(w^2-w+1)*U*V+(w-1)*(U^2+V^2))*hw
  dsimp [A,U,V] at e;linear_combination e

noncomputable def m (r : K) := -(r^3+3*r^2-6*r+1)/(27*(r-1))
noncomputable def d (r : K) := -(r^3-6*r^2+3*r+1)/(27*(r-1))

variable [CharZero K]

/-- Coefficient matching in the two cubics leaves one free parameter. -/
theorem normalized {C D M : K} (h1 : 3*D+1-3*C=3*M)
    (h2 : 3*D^2+C^3-3*C*D=3*M^2) :
    let r:=3*C-1
    r≠1 ∧ M=m r ∧ D=d r := by
  let r:=3*C-1
  have eq : 27*(r-1)*D= -(r^3-6*r^2+3*r+1) := by
    dsimp [r];linear_combination 27*h2-9*(3*M+3*D+1-3*C)*h1
  have ne : r≠1 := by intro bad;rw [bad] at eq;norm_num at eq
  refine ⟨ne,?_,?_⟩
  · change M=m r
    unfold m
    apply (eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ne))).2
    dsimp [r] at eq ⊢;linear_combination eq-9*(3*C-2)*h1
  · change D=d r
    unfold d
    apply (eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ne))).2
    linear_combination eq

theorem parameter {r : K} (ne : r≠1) :
    729*(r-1)^2*((m r)^3-(d r)^3)= -r*(r^2-r+1)^3 := by
  unfold m d
  field_simp [sub_ne_zero.mpr ne];ring

omit [CharZero K] in
theorem elliptic {n r v : K} (h : r*(1-r)=n*v^3) :
    (4*n*(1-2*r))^2=(-4*n*v)^3+16*n^2 := by linear_combination -64*n^2*h

/-- Two positive polynomial families, with all coordinates integral at
integer parameters. -/
theorem classical_families (k t : ℤ) :
    (9*k*t^4)^3+(3*k*t-9*k*t^4)^3+(k-9*k*t^3)^3=k^3 ∧
    (k-6*k*t^3)^3+(-6*k*t^2)^3+(k+6*k*t^3)^3=2*k^3 := by constructor <;> ring

omit [CharZero K] in
/-- A degree-three map to the split branch model must match a rational
branch point with a cube and match the second-degree coefficient. -/
theorem split_degree_three_target {n c b : K} (hn : n≠0)
    (quadratic : b*(n-c^3)=c^2) (constant : b^3*(n-c^3)=1) : n=2*c^3 := by
  have h : c^6=(n-c^3)^2 := calc
    c^6 = (c^2)^3 := by ring
    _ = (b*(n-c^3))^3 := by rw [quadratic]
    _ = (b^3*(n-c^3))*(n-c^3)^2 := by ring
    _ = (n-c^3)^2 := by rw [constant,one_mul]
  have zero : n*(n-2*c^3)=0 := by linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hn)

omit [CharZero K] in
/-- The explicit degree-three map from the reciprocal second quotient
to the elliptic cubic with three rational branch values. -/
theorem split_degree_three_map {c a x y q : K} (ne : c*x-1≠0)
    (twist : q^3=6*c*a^2) (point : a^2*y^3=x*(2*c^3*x^3-(1+c*x)^3)) :
    let R := ((c*x-1)^3-6*c*x)/(c*x-1)^3
    R*(1-R)=(q*y/(c*x-1)^2)^3 := by
  dsimp only
  field_simp [ne]
  rw [twist]
  linear_combination -6*c*point

end ThreeCubesResearch.CubicThirdMonomial
