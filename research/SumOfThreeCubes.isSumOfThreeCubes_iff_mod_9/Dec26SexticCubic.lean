import Dec26SexticNorm

/-! Coordinates expressing the sextic norm family in terms of a binary
cubic with equal end coefficients, including its two classical covariants. -/

namespace ThreeCubesResearch.SexticCubic
open SexticPair

def left (n u a p q : ℚ) :=
  u^3/2+u*a-n*(p^3+6*p*q^2-2*q^3)
def right (n u a p q : ℚ) :=
  u^3/2-u*a-n*(q^3+6*q*p^2-2*p^3)

def L (n A B : ℚ) := A+B+9*n
def M (n A B : ℚ) := A*B-27*n^2
def F (n A B p q : ℚ) :=
  -n*p^3+(B+6*n)*p^2*q+(A+6*n)*p*q^2-n*q^3
def R (n A B p q : ℚ) :=
  (A*p*q^2-B*p^2*q+3*n*(p-q)*(p^2-p*q+q^2))/2

def Δ (n A B : ℚ) :=
  (B+6*n)^2*(A+6*n)^2+4*n*((A+6*n)^3+(B+6*n)^3)
    -27*n^4+18*n^2*(A+6*n)*(B+6*n)

def H (n A B p q : ℚ) :=
  ((B+6*n)^2+3*n*(A+6*n))*p^2+((B+6*n)*(A+6*n)-9*n^2)*p*q+
    ((A+6*n)^2+3*n*(B+6*n))*q^2

def G (n A B p q : ℚ) :=
  (-3*n*p^2+2*(B+6*n)*p*q+(A+6*n)*q^2)*
    (((B+6*n)*(A+6*n)-9*n^2)*p+2*((A+6*n)^2+3*n*(B+6*n))*q)-
  ((B+6*n)*p^2+2*(A+6*n)*p*q-3*n*q^2)*
    (2*((B+6*n)^2+3*n*(A+6*n))*p+((B+6*n)*(A+6*n)-9*n^2)*q)

theorem disc (n A B : ℚ) : Δ n A B = M n A B ^ 2 + 4*n*L n A B ^ 3 := by
  unfold Δ M L
  ring

variable {n u a A B p q t w : ℚ}

theorem split (n u a p q : ℚ) :
    S n u a ((p+q)/2) (p-q) = left n u a p q*right n u a p q - 27*n^2*(p*q)^3 ∧
    coeff n u a ((p+q)/2) (p-q) =
      -p*left n u a p q - q*right n u a p q - 9*n*(p*q)^2 := by
  unfold S coeff K left right
  constructor <;> ring

theorem coordinates :
    (left n u a p q=A*p*q^2 ∧ right n u a p q=B*p^2*q) ↔
    (u^3=F n A B p q ∧ u*a=R n A B p q) := by
  unfold left right F R
  constructor
  · rintro ⟨h,k⟩
    constructor
    · linear_combination h+k
    · linear_combination h/2-k/2
  · rintro ⟨h,k⟩
    constructor
    · linear_combination h/2+k
    · linear_combination h/2-k

theorem components (hf : u^3=F n A B p q) (hr : u*a=R n A B p q) :
    S n u a ((p+q)/2) (p-q) = (p*q)^3*M n A B ∧
    coeff n u a ((p+q)/2) (p-q) = -(p*q)^2*L n A B := by
  obtain ⟨x,y⟩ := (coordinates.mpr ⟨hf,hr⟩)
  obtain ⟨s,c⟩ := split n u a p q
  rw [x,y] at s c
  unfold M L
  constructor
  · linear_combination s
  · linear_combination c

theorem hessian (hf : u^3=F n A B p q) (hr : u*a=R n A B p q) :
    3*u^2*Z n u a ((p+q)/2) (p-q) = -(p*q)^2*H n A B p q := by
  let g := (p+q)/2
  calc
    _ = -((u*a)^2+3*(u^3)^2/4+6*n*u^3*g*K g (p-q)) := by unfold Z g; ring
    _ = _ := by rw [hf,hr]; unfold F R g K H; ring

set_option maxHeartbeats 1000000 in
theorem jacobian (hf : u^3=F n A B p q) (hr : u*a=R n A B p q) :
    9*u^3*D n u a ((p+q)/2) (p-q) = -(p*q)^3*G n A B p q := by
  let g := (p+q)/2
  let h := p-q
  calc
    _ = 9*(2*(u*a)^3/9+2*(u*a)*n*g*u^3*K g h-(u*a)*(u^3)^2/2+
        9*g^2*h*n*(u^3)^2/2+3*h^3*n*(u^3)^2/8) := by unfold D g h; ring
    _ = _ := by rw [hf,hr]; unfold F R g h K G; ring

#print axioms disc
#print axioms coordinates
#print axioms components
#print axioms hessian
#print axioms jacobian

end ThreeCubesResearch.SexticCubic
