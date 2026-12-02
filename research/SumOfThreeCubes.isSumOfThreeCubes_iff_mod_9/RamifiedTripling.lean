module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic

namespace ThreeCubesResearch.RamifiedTripling

@[expose] public def L {R : Type*} [CommRing R] (a b c : R) : R :=
  a^2+b^2+c^2-a*b-b*c-c*a
@[expose] public def M {R : Type*} [CommRing R] (a b c : R) : R :=
  a^2*b+b^2*c+c^2*a-3*a*b*c
@[expose] public def N {R : Type*} [CommRing R] (a b c : R) : R :=
  a^2*c+c^2*b+b^2*a-3*a*b*c

/-- Recover the quadratic coefficient of the unknown integral-root cubic. -/
public theorem middle {R : Type*} [CommRing R] (a b c g h S K : R)
    (sm : a+b+c=2*S) (pr : a*b*c=K)
    (g1 : M a b c=g*L a b c) (h1 : N a b c=h*L a b c) :
    (3*(g+h)+2*S)*(a*b+b*c+c*a)=4*S^2*(g+h)+9*K := by
  have l : L a b c=4*S^2-3*(a*b+b*c+c*a) := by
    unfold L;linear_combination (a+b+c+2*S)*sm
  have plus : M a b c+N a b c=(2*S)*(a*b+b*c+c*a)-9*K := by
    unfold M N;linear_combination (a*b+b*c+c*a)*sm-9*pr
  rw [g1,h1,l] at plus
  linear_combination -plus

/-- The middle coefficient can be evaluated without a division. -/
public theorem middle_direct {R : Type*} [Field R] (a b c g h S : R) (ln : L a b c≠0)
    (sm : a+b+c=2*S) (g1 : M a b c=g*L a b c) (h1 : N a b c=h*L a b c) :
    a*b+b*c+c*a=2*S*(g+h)-3*(g^2-g*h+h^2) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 ln)
  calc
    (L a b c)^2*(a*b+b*c+c*a) =
        (a+b+c)*L a b c*(M a b c+N a b c)-3*((M a b c)^2-M a b c*N a b c+(N a b c)^2) := by
      unfold M N L;ring
    _ = _ := by rw [g1,h1,sm];ring

/-- Its cubic has square discriminant, so any rational linear factor gives
all of its roots over the rationals. -/
public theorem cubic_discriminant {R : Type*} [Field R] (g h C : R) (gg : g≠0) (hh : h≠0) :
    let S2:=g^2/h+h^2/g+C
    let K:=g*h*C
    let E:=S2*(g+h)-3*(g^2-g*h+h^2)
    S2^2*E^2-4*E^3-4*S2^3*K-27*K^2+18*S2*E*K =
      ((g-h)*(S2^2-3*E))^2 := by dsimp only;field_simp;ring

/-- The fraction formula for [3] preserves the complementary total and product. -/
public theorem triple_map {R : Type*} [Field R] (a b c : R)
    (ln : L a b c ≠ 0) (mn : M a b c ≠ 0) (nn : N a b c ≠ 0) :
    let l:=L a b c
    let m:=M a b c
    let n:=N a b c
    let A:=m^2/(n*l)
    let B:=n^2/(m*l)
    let C:=a*b*c*l^2/(m*n)
    A+B+C=a+b+c ∧ A*B*C=a*b*c ∧ A^2*B=(m/l)^3 ∧ A*B^2=(n/l)^3 := by
  dsimp only
  constructor
  · field_simp
    unfold M N L;ring
  constructor
  · field_simp
  constructor <;> field_simp

/-- The two chord steps give, respectively, the x-coordinates of [2] and [3].
The support polynomial for the latter is M*N/L². -/
public theorem chord {R : Type*} [Field R] (a b c : R)
    (an : a≠0) (bn : b≠0) (ab : a-b≠0) (ln : L a b c≠0) :
    let X:= -a*b
    let Y:= a^2*b
    let X2:= a*b*(a-c)*(b-c)/(a-b)^2
    let Y2:= -a*b^2*(a-c)^3/(a-b)^3
    let A1:=a+b+c
    let slope := (Y-Y2)/(X-X2)
    let X3:=slope^2+A1*slope-X-X2
    let Y3:= -(slope+A1)*X3-Y+slope*X-a*b*c
    X3= -(M a b c*N a b c)/(L a b c)^2 ∧ Y3=(M a b c/L a b c)^3 := by
  dsimp only
  have dx : -a*b-a*b*(a-c)*(b-c)/(a-b)^2= -a*b*L a b c/(a-b)^2 := by
    field_simp;unfold L;ring
  rw [dx]
  have l : (a^2*b- -a*b^2*(a-c)^3/(a-b)^3)/(-a*b*L a b c/(a-b)^2)=
      -(a*(a-b)^3+b*(a-c)^3)/((a-b)*L a b c) := by field_simp;ring
  rw [l]
  constructor <;> field_simp <;> simp only [M,N,L] <;> ring

/-- A split monic cubic with the right total and product gives a solution at
the *specified* target. -/
public theorem repair (S n K a b c : ℤ) (hk : 3*K=S^3-n)
    (sm : a+b+c=2*S) (pr : a*b*c=K) :
    (S-a)^3+(S-b)^3+(S-c)^3=n := by
  have hc : c=2*S-a-b := by omega
  rw [hc] at pr ⊢
  linear_combination -3*pr-hk

/-- A two-parameter family of primitive denominator-three old points with an
actual integral tripling preimage on the same fixed-total fiber. -/
public theorem family {R : Type*} [CommRing R] (r s : R) :
    let S:=3*r*s*(3*r+s)
    let n:=3*(r*s)^3*(3*r+s)*((3*r+s)^2+72*(3*r-s)^2)
    (r*s*(-15*r+7*s))^3+(r*s*(3*r+s))^3+(r*s*(21*r-5*s))^3=n ∧
    (3*S-108*r^3)^3+(3*S-4*s^3)^3+(-3*S+108*r^3+4*s^3)^3=27*n := by
  dsimp;constructor <;>ring

/-- The old and new triples in the family are related by the displayed elliptic
tripling coordinates, with both Fourier coefficients identified exactly. -/
public theorem family_image {R : Type*} [CommRing R] (r s : R) :
    let a:=4*r*s*(6*r-s)
    let b:=2*r*s*(3*r+s)
    let c:=4*r*s*(2*s-3*r)
    L a b c=108*r^2*s^2*(s-3*r)^2 ∧ M a b c=12*r^2*s*L a b c ∧
      N a b c=4*r*s^2*L a b c ∧
      (12*r^2*s)^2=(36*r^3)*(4*r*s^2) ∧ 3*(4*r*s^2)^2=(4*s^3)*(12*r^2*s) := by
  dsimp only [L,M,N]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

/-- At r=1, s=p-3 the common target has valuation exactly one at every
prime p distinct from two and three. -/
public theorem family_prime (p : ℤ) (hp : Prime p) (p2 : ¬p∣2) (p3 : ¬p∣3) :
    let n:=3*(p-3)^3*p*(p^2+72*(6-p)^2)
    p∣n ∧ ¬p^2∣n := by
  let f:=p^2+72*(6-p)^2
  have h1 : ¬p∣p-3 := by
    rintro ⟨t,ht⟩
    exact p3 ⟨1-t,by linear_combination -ht⟩
  have hn : ¬p∣f := by
    intro h
    have eq : 2^5*3^4=f-p*(73*p-864) := by dsimp [f];ring
    have z : p∣(2:ℤ)^5*3^4 := eq ▸ dvd_sub h (dvd_mul_right _ _)
    exact (hp.dvd_mul.1 z).elim (fun v=>p2 (hp.dvd_of_dvd_pow v)) (fun v=>p3 (hp.dvd_of_dvd_pow v))
  let q:=3*(p-3)^3*f
  have qn : ¬p∣q := by
    intro h
    rcases hp.dvd_mul.1 h with h|h
    · exact (hp.dvd_mul.1 h).elim p3 (fun v=>h1 (hp.dvd_of_dvd_pow v))
    · exact hn h
  change p∣3*(p-3)^3*p*f ∧ ¬p^2∣3*(p-3)^3*p*f
  have eq : 3*(p-3)^3*p*f=p*q := by dsimp [q];ring
  rw [eq]
  refine ⟨dvd_mul_right _ _,?_⟩
  rintro ⟨t,ht⟩
  apply qn
  refine ⟨t,mul_left_cancel₀ hp.ne_zero ?_⟩
  linear_combination ht

public theorem primitive (r s : ℤ) (hs : ¬3∣s) : ¬3∣3*(3*r*s*(3*r+s))-4*s^3 := by
  intro h
  have q : 3∣4*s^3 := by omega
  have so : 3∣s^3 := (Int.prime_three.dvd_mul.1 q).resolve_left (by decide)
  exact hs (Int.prime_three.dvd_of_dvd_pow so)

#print axioms middle
#print axioms middle_direct
#print axioms cubic_discriminant
#print axioms triple_map
#print axioms chord
#print axioms repair
#print axioms family
#print axioms family_image
#print axioms family_prime
#print axioms primitive
end ThreeCubesResearch.RamifiedTripling
