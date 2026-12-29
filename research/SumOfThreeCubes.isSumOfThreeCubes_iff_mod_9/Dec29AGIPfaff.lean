import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
An alternating matrix for the projective sum of three cubes. In all formulas
the four projective coordinates are (X, U-X, t+e*D, D) and n=e^3+3*c.
The kernel has free coordinates d,h over the rationals. Over the integers a
choice of the matrix parameter g absorbs a remaining congruence.
-/
namespace ThreeCubesResearch.AGI.Pfaff

def pf (U t D m k l C L A B : ℤ) : ℤ :=
  U*(l*U-C*B+L*A)+t*(k*U+t*B-3*D*A)-D*(m*U+t*L-3*D*C)

def offset (t X D e c g : ℤ) : ℤ :=
  t+3*e*c*D-3*g*(e^2+g)*D-3*(e^2+2*g)*X

theorem pfaffian (X U t D e c g : ℤ) :
    pf U t D (offset t X D e c g) ((1-c)*D) (3*X-U) (c*D)
      (-3*X-3*g*D) (X+(e^2+g)*D) (-t-3*e*D) =
    (e^3+3*c)*D^3-X^3-(U-X)^3-(t+e*D)^3 := by
  unfold pf offset
  ring

def delta (b d h p q : ℤ) : ℤ :=
  -3*b^2*d-b*h^2-3*d^2*q+d*h*p

structure Kernel (X U t D e c g a b d h p q : ℤ) : Prop where
  row1 : U*b-t*d-D*h=0
  row2 : -U*a+offset t X D e c g*d+(1-c)*D*h-t*p-3*D*q=0
  row3 : t*a-offset t X D e c g*b+(3*X-U)*h+c*D*p+(-3*X-3*g*D)*q=0
  row4 : D*a-(1-c)*D*b-(3*X-U)*d+(X+(e^2+g)*D)*p+(-t-3*e*D)*q=0
  row5 : t*b-c*D*d-(X+(e^2+g)*D)*h+U*q=0
  row6 : 3*D*b+3*(X+g*D)*d+(t+3*e*D)*h-U*p=0

variable {X U t D e c g a b d h p q : ℤ}

theorem norm (v : Kernel X U t D e c g a b d h p q) :
    delta b d h p q*U = -D*((h-e*d)^3+(e^3+3*c)*d^3) := by
  unfold delta
  linear_combination (-h^2-3*b*d)*v.row1 - 3*d^2*v.row5 - d*h*v.row6

private theorem complete {m k l C L A B : ℤ} (hu : U≠0) (hd : D≠0)
    (cop : IsCoprime D U) (hs : pf U t D m k l C L A B=0)
    (r1 : U*b-t*d-D*h=0) (r5 : t*b-C*d-A*h+U*q=0) (r6 : 3*D*b-L*d-B*h-U*p=0) :
    ∃ a : ℤ, -U*a+m*d+k*h-t*p-3*D*q=0 ∧ t*a-m*b+l*h+C*p+L*q=0 ∧
      D*a-k*b-l*d+A*p+B*q=0 := by
  unfold pf at hs
  let R := k*b+l*d-A*p-B*q
  have e2 : D*(m*d+k*h-t*p-3*D*q)=U*R := by
    apply mul_left_cancel₀ hu
    dsimp [R]
    linear_combination (-3*D^2+U*B)*r5 - (-D*t+U*A)*r6 - d*hs -
      (-3*A*D+B*t+U*k)*r1
  have e3 : D*(-m*b+l*h+C*p+L*q) = -t*R := by
    apply mul_left_cancel₀ hu
    dsimp [R]
    linear_combination (D*L-t*B)*r5 - (D*C-t*A)*r6 + b*hs -
      (A*L-B*C+U*l)*r1
  have dR : D∣R := cop.dvd_of_dvd_mul_left ⟨_,e2.symm⟩
  obtain ⟨a,ha⟩ := dR
  refine ⟨a,?_,?_,?_⟩
  · apply mul_left_cancel₀ hd
    linear_combination e2 + U*ha
  · apply mul_left_cancel₀ hd
    linear_combination e3 - t*ha
  · dsimp [R] at ha
    linear_combination -ha

theorem lift (hu : U≠0) (hd : D≠0)
    (cop3 : IsCoprime U 3) (copD : IsCoprime U D) (copd : IsCoprime U d)
    (hs : X^3+(U-X)^3+(t+e*D)^3 = (e^3+3*c)*D^3)
    (r1 : U*b=t*d+D*h) :
    ∃ g a p q : ℤ, Kernel X U t D e c g a b d h p q := by
  let B := 3*D*b+3*X*d+(t+3*e*D)*h
  obtain ⟨r,s,eq⟩ : IsCoprime U (3*D*d) := (cop3.mul_right copD).mul_right copd
  let g := -s*B
  let p := r*B
  have r6 : 3*D*b+3*(X+g*D)*d+(t+3*e*D)*h-U*p=0 := by
    dsimp [p,g]
    linear_combination -B*eq
  have dq : U∣ -t*b+c*D*d+(X+(e^2+g)*D)*h := by
    let A := 3*D^2*e^2+3*D^2*g+3*D*e*t+3*D*X+t^2
    have cd2 : IsCoprime U (D^2) := by rw [pow_two]; exact copD.mul_right copD
    apply (cop3.mul_right cd2).dvd_of_dvd_mul_left
    refine ⟨(U^2-3*U*X+3*X^2)*d-D*t*p+b*A,?_⟩
    dsimp [A]
    linear_combination -d*hs-D*t*r6-(3*D^2*e^2+3*D^2*g+3*D*e*t+3*D*X+t^2)*r1
  obtain ⟨q,hq⟩ := dq
  have r5 : t*b-c*D*d-(X+(e^2+g)*D)*h+U*q=0 := by linear_combination -hq
  have row : U*b-t*d-D*h=0 := by linear_combination r1
  have zero := pfaffian X U t D e c g
  have zero' : pf U t D (offset t X D e c g) ((1-c)*D) (3*X-U) (c*D)
      (-3*X-3*g*D) (X+(e^2+g)*D) (-t-3*e*D)=0 := by linear_combination zero-hs
  obtain ⟨a,ra,rb,rc⟩ := complete hu hd copD.symm zero' row r5
    (by linear_combination r6 : 3*D*b-(-3*X-3*g*D)*d-(-t-3*e*D)*h-U*p=0)
  exact ⟨g,a,p,q,row,ra,rb,rc,r5,r6⟩

/-- The two linear forms cutting out the norm in the tangent chart. -/
theorem tangent (a b c r x y z w n : ℤ)
    (onS : a^3+b^3+c^3-n*r^3=0) (tan : a^2*x+b^2*y+c^2*z-n*r^2*w=0) :
    ((x+y)*c-(a+b)*z)^3+n*((a+b)*w-(x+y)*r)^3 =
      -(a+b)^2*((a+b)*(x^3+y^3+z^3-n*w^3)-3*(x+y)*(x^2*a+y^2*b+z^2*c-n*w^2*r)) := by
  linear_combination (x+y)^3*onS-3*(a+b)*(x+y)^2*tan

theorem tangent_lattice (a b c r x y z w F M : ℤ) :
    (r*F-3*w*M)*((x+y)*c-(a+b)*z)+(c*F-3*z*M)*((a+b)*w-(x+y)*r) =
      ((a+b)*F-3*(x+y)*M)*(c*w-r*z) := by ring

theorem constant {C : ℤ} (hu : U≠0) (v : Kernel X U t D e c g a b d h p q)
    (hn : (h-e*d)^3+(e^3+3*c)*d^3 = -C*U) :
    delta b d h p q = C*D := by
  apply mul_right_cancel₀ hu
  linear_combination norm v-D*hn

/-- Two finite exceptional-coordinate checks for the Richmond center. -/
theorem richmond (u : ℤ) :
    let A := u^3+1
    let B := 3*u^2-1-u^3
    let C := 3*u*(u-1)
    (6*u-3)*B+(2*u^2-5*u-2)*C=3 ∧
    (-2133*u^7+5670*u^6-4446*u^5-5805*u^4+4428*u^3+1548*u^2-1539*u-513)*(B-C)
    +(-237*u^2-81*u+685)*(A^3+B^3)=513 := by
  dsimp
  constructor <;> ring

#print axioms pfaffian
#print axioms norm
#print axioms lift
#print axioms tangent
#print axioms tangent_lattice
#print axioms constant
#print axioms richmond

end ThreeCubesResearch.AGI.Pfaff
