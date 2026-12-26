import Dec26SexticNorm

/-! Keep the multiplier fixed. The zero specialization, despite the
apparent division by h in the coefficient, gives a full conic. -/
namespace ThreeCubesResearch.SexticPair

def rate (d h : ℚ) := 2*d+(d^2+3/4)*h
def G (d h : ℚ) := 1+d*h
def A (n u d h : ℚ) := (n*rate d h*(K (G d h) h+1)-u^3*d)/u
def F (n u : ℚ) := u^6-20*n*u^3-8*n^2

variable {n u d h : ℚ}

theorem fixed (hu : u≠0) (n d h : ℚ) :
    coeff n u (A n u d h) (G d h) h=n-u^3 := by
  unfold coeff A
  rw [show u*h*((n*rate d h*(K (G d h) h+1)-u^3*d)/u) =
    h*(n*rate d h*(K (G d h) h+1)-u^3*d) by field_simp]
  have e : h*rate d h=K (G d h) h-1 := by unfold G K rate; ring
  unfold G at e ⊢
  linear_combination -n*(K (1+d*h) h+1)*e

theorem conic (n u a : ℚ) :
    coeff n u a 1 0=n-u^3 ∧
    4*S n u a 1 0=F n u-4*u^2*a^2 ∧
    12*Z n u a 1 0= -(4*a^2+3*u^4+24*n*u) ∧
    3*D n u a 1 0=2*a*(u*(n-u^3)-Z n u a 1 0) ∧
    S n u a 1 0=3*u^2*Z n u a 1 0-(u^3+2*n)*(n-u^3) := by
  simp only [coeff,S,F,Z,D,K]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem at_zero (n u d : ℚ) : A n u d 0=d*(4*n-u^3)/u := by
  unfold A G K rate
  ring

theorem repeated (hu : u≠0) (n : ℚ) :
    let a := A n u (-3/2) 1
    let g := G (-3/2) 1
    S n u a g 1= -2*(n-u^3)^2 ∧ D n u a g 1=0 ∧ Z n u a g 1=u*(n-u^3) := by
  have e : A n u (-3/2) 1=3*u^2/2 := by
    unfold A rate K G
    field_simp
    ring
  dsimp only
  rw [e]
  unfold S D Z K G
  refine ⟨?_,?_,?_⟩ <;> ring

theorem scale (n u a g h w : ℚ) :
    S (n*w^3) (u*w) (a*w^2) g h=w^6*S n u a g h ∧
    D (n*w^3) (u*w) (a*w^2) g h=w^6*D n u a g h ∧
    Z (n*w^3) (u*w) (a*w^2) g h=w^4*Z n u a g h := by
  unfold S D Z
  refine ⟨?_,?_,?_⟩ <;> ring

theorem scale_A (n u d h : ℚ) {w : ℚ} (hw : w≠0) :
    A (n*w^3) (u*w) d h=A n u d h*w^2 := by
  by_cases hu : u=0
  · simp [hu,A]
  unfold A
  field_simp

#print axioms fixed
#print axioms conic
#print axioms repeated
#print axioms scale_A
end ThreeCubesResearch.SexticPair
