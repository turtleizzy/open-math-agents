import Mathlib.NumberTheory.FLT.Three
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

/-! Two integral cubic twists with the same multiplier, and the obstruction at one. -/
namespace ThreeCubesResearch.ReciprocalSquarefreeTwists

theorem shift {R : Type*} [CommRing R] {a b z c u n k : R}
    (sum : 3*c*u^2*(a+b) = n) (dif : b-a = c^2*u)
    (level : a^3+b^3+z^3=n*k) :
    (c*a+u*k)^3+(c*b-u*k)^3+(c*z)^3 = n*k^2 := by
  linear_combination c^3*level + k^2*sum - c*k*sum*c^2
    - 3*c^2*u*k*(a+b)*dif

theorem integral_shift {R : Type*} [CommRing R] {a b z c h n k : R}
    (sum : 3*(a+b)=n*c) (dif : b-a=c) (factor : c*h=k)
    (level : a^3+b^3+z^3=n*k) :
    (c*a+h)^3+(c*b-h)^3+(c*z)^3 = n*k^2 := by
  calc
    _ = c^3*(a^3+b^3+z^3)-3*c^2*h*(a+b)*(b-a)+3*c*h^2*(a+b) := by ring
    _ = c^3*(n*k)-c^3*h*(n*c)+c*h^2*(n*c) := by rw [level,dif,←sum]; ring
    _ = _ := by rw [←factor]; ring

/-- Four integral polynomials for the squarefree sieve. -/
inductive Case where | oddUnit | evenUnit | oddThree | evenThree

structure Row where
  n : ℤ
  a : ℤ
  b : ℤ
  z : ℤ
  c : ℤ
  h : ℤ

def row (i : Case) (r s : ℤ) : Row :=
  let low := s-3*s^2+3*s^3
  let high := 1+3*s+9*s^2+9*s^3
  match i with
  | .oddUnit   => ⟨2*r+1,r-1,r+2,(2*r+1)*(3*s-1),3,2-r^2-r+3*(2*r+1)^2*low⟩
  | .evenUnit  => ⟨2*r,2*r-3,2*r+3,2*r*(3*s+1),6,9+2*r^2*high⟩
  | .oddThree  => ⟨3*(2*r+1),r,r+1,(2*r+1)*(3*s-1),1,-r*(r+1)+3*(2*r+1)^2*low⟩
  | .evenThree => ⟨6*r,2*r-1,2*r+1,2*r*(3*s+1),2,1+2*r^2*high⟩

theorem four_cases (i : Case) (r s : ℤ) :
    let A := row i r s
    let k := A.c*A.h
    A.a^3+A.b^3+A.z^3 = A.n*k ∧
      (A.c*A.a+A.h)^3+(A.c*A.b-A.h)^3+(A.c*A.z)^3=A.n*k^2 := by
  intro A k
  have level : A.a^3+A.b^3+A.z^3=A.n*k := by cases i <;> dsimp [k,A,row] <;> ring
  exact ⟨level, integral_shift (by cases i <;> dsimp [A,row] <;> ring)
    (by cases i <;> dsimp [A,row] <;> ring) rfl level⟩

def multiplier (r t : ℤ) : ℤ := 3*r^2+3*r+1+3*(2*r+1)^2*t^3

theorem joint (r t : ℤ) :
    (3*r+1)^3+(3*r+2)^3+(3*(2*r+1)*t)^3 =
        (9*(2*r+1))*multiplier r t ∧
    (3*r+1+multiplier r t)^3+(3*r+2-multiplier r t)^3+(3*(2*r+1)*t)^3 =
        (9*(2*r+1))*(multiplier r t)^2 := by
  constructor
  · unfold multiplier
    ring
  · simpa using shift (a:=3*r+1) (b:=3*r+2) (z:=3*(2*r+1)*t) (c:=1) (u:=1)
      (n:=9*(2*r+1)) (k:=multiplier r t) (by ring) (by ring) (by unfold multiplier; ring)

theorem residual_norm {R : Type*} [CommRing R] {n k s t x y w : R}
    (line : s*x+t*y=n*k*w) :
    n*w^3-(n*k*x^3+3*s*x^2*y+3*t*x*y^2+n*k^2*y^3) =
      n*(w^3-k*x^3-k^2*y^3-3*k*x*y*w) := by
  linear_combination -3*x*y*line

/-- A rational zero of the multiplier cubic forces a zero fixed summand.
With a = e(m-f)/2 and b = e(m+f)/2 this occurs only for n = ±3. -/
theorem no_multiplier_root {a b z : ℚ} (sum : a+b≠0)
    (ha : a≠0) (hb : b≠0) : a^3+b^3+z^3≠0 := by
  intro zero
  have hz : z ≠ 0 := by
    rintro rfl
    have e : a = -b := (show Odd 3 by decide).pow_injective (by linear_combination zero)
    exact sum (by rw [e]; ring)
  exact fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree
    a b (-z) ha hb (neg_ne_zero.mpr hz) (by linear_combination zero)

/-- The homogeneous form of every reciprocal shift, allowing projective scaling.
At an ordinary residue point modulo p the scalar M is a unit and the power
of p in the cube sum doubles. -/
theorem homogeneous_shift {R : Type*} [CommRing R] (a b z : R) :
    let f := a^3+b^3+z^3
    let M := 3*(a+b)*(b-a)
    (M*a+f)^3+(M*b-f)^3+(M*z)^3 = 9*(a+b)^2*(b-a)*f^2 := by
  dsimp
  ring

private theorem no_ratio {v : ℚ} (h : v^3-3*v^2+1=0) : False := by
  open Polynomial in
  let f : ℤ[X] := X^3 + (C (-3) * X^2 + C 1)
  have hf : f.Monic := by
    apply Polynomial.monic_X_pow_add
    compute_degree!
  have he : Polynomial.aeval v f = 0 := by
    norm_num [f, map_ofNat]
    linarith
  obtain ⟨j,hj,dv⟩ := exists_integer_of_is_root_of_monic hf he
  change v = (j : ℚ) at hj
  have jd : j ∣ (1:ℤ) := by simpa [f,Polynomial.coeff_X_pow] using dv
  have lo := Int.le_of_dvd (by decide : 0 < (1:ℤ)) (neg_dvd.mpr jd)
  have hi := Int.le_of_dvd (by decide : 0 < (1:ℤ)) jd
  have nz : j ≠ 0 := by rintro rfl; norm_num at jd
  have e : j=1 ∨ j= -1 := by omega
  rcases e with e|e <;> norm_num [hj,e] at h

private theorem cubic_sixteen {x y : ℚ} (h : y^2=x^3+16) : x=0 := by
  by_contra hx
  let u := (x^3+64)/x^2
  let v := y*(x^3-128)/x^3
  have curve : v^2=u^3-432 := by
    dsimp [u,v]
    field_simp [hx]
    linear_combination (x^3-128)^2*h
  have un : u≠0 := by
    intro z
    rw [z] at curve
    nlinarith [sq_nonneg v]
  have cube : (36+v)^3+(36-v)^3=(6*u)^3 := by
    linear_combination 216*curve
  have vcase : 36+v=0 ∨ 36-v=0 := by
    by_contra! hn
    exact fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree
      _ _ _ hn.1 hn.2 (mul_ne_zero (by norm_num) un) cube
  have eu : u=12 := by
    apply (show Odd 3 by decide).pow_injective
    rcases vcase with ev|ev <;> nlinarith only [curve,ev,congrArg (fun a : ℚ => a^2) ev]
  have hnum : x^3 + 64 = 12*x^2 := (div_eq_iff (pow_ne_zero _ hx)).mp eu
  apply no_ratio (v:=x/4)
  linear_combination hnum/64

/-- Even allowing a rational third coordinate, this whole fixed-pair family reaches
the original level only for the two parameters corresponding to n = ±9. -/
theorem line_at_one {m z : ℚ} (hm : m≠0)
    (sol : ((3*m-1)/2)^3+((3*m+1)/2)^3+z^3=9*m) : m=1 ∨ m = -1 := by
  have eq : (4/m)^2 = (4*z/(3*m))^3+16 := by
    field_simp [hm]
    linear_combination -64*sol
  have hz := cubic_sixteen eq
  have z0 : z=0 := by simpa [hm] using hz
  rw [z0] at sol
  have fac : m*(m-1)*(m+1)=0 := by linear_combination 4*sol/27
  rcases mul_eq_zero.mp fac with t|t
  · exact Or.inl (by linarith [(mul_eq_zero.mp t).resolve_left hm])
  · exact Or.inr (by linarith)

theorem different_plane :
    (7:ℤ)^3+8^3=45*19 ∧ (-11:ℤ)^3+26^3=45*19^2 ∧
    ∀ a b : ZMod 7, a^3+b^3 ≠ 45 := by
  exact ⟨by norm_num,by norm_num,by decide⟩

#print axioms integral_shift
#print axioms four_cases
#print axioms shift
#print axioms joint
#print axioms homogeneous_shift
#print axioms no_multiplier_root
#print axioms residual_norm
#print axioms line_at_one
#print axioms different_plane
end ThreeCubesResearch.ReciprocalSquarefreeTwists
