import Dec26SexticCubic

/-! For an exact pair sum the two covariants have polynomial quotients.
The parameter d is allowed to be rational. -/

namespace ThreeCubesResearch.SexticCubic

def K₁ (p q : ℚ) := p^2-p*q+q^2
def H₁ (n A B p q : ℚ) :=
  (B+3*n)*p^2+6*n*p*q+(A+3*n)*q^2
def C (n A B p q : ℚ) :=
  -2*B*p^3-18*n*p^2*q+18*n*p*q^2+2*A*q^3
def E (n A B p q : ℚ) :=
  2*A*p^3+3*A*p*q^2-4*A*q^3+4*B*p^3-3*B*p^2*q-2*B*q^3+27*n*(p^3-q^3)

def h (n A B s d p q : ℚ) := H₁ n A B p q-s^2*d*K₁ p q
def j (n A B s d p q : ℚ) := d*C n A B p q+s*E n A B p q

theorem factors (n A B p q : ℚ) :
    H n A B p q=L n A B*H₁ n A B p q-M n A B*K₁ p q ∧
    G n A B p q=L n A B^2*C n A B p q+M n A B*E n A B p q := by
  unfold H L H₁ M K₁ G C E
  constructor <;> ring

set_option maxHeartbeats 1500000 in
theorem relation (n A B p q : ℚ) :
    4*H n A B p q^3-G n A B p q^2=27*Δ n A B*F n A B p q^2 := by
  unfold Δ H G F
  ring

variable {n A B s d p q u : ℚ}

theorem normalized (hl : L n A B=s*d^2) (hm : M n A B=(s*d)^3) (p q : ℚ) :
    H n A B p q=s*d^2*h n A B s d p q ∧
    G n A B p q=s^2*d^3*j n A B s d p q ∧
    Δ n A B=s^3*d^6*(s^3+4*n) := by
  obtain ⟨h₁,h₂⟩ := factors n A B p q
  rw [h₁,h₂,disc,hl,hm]
  unfold h j
  refine ⟨?_,?_,?_⟩ <;> ring

theorem reduced (hl : L n A B=s*d^2) (hm : M n A B=(s*d)^3)
    (hs : s≠0) (hd : d≠0) (p q : ℚ) :
    4*h n A B s d p q^3-s*j n A B s d p q^2 =
      27*(s^3+4*n)*F n A B p q^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := normalized hl hm p q
  have he := relation n A B p q
  rw [h₁,h₂,h₃] at he
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hs) (pow_ne_zero 6 hd))
  linear_combination he

theorem triple (hl : L n A B=s*d^2) (hm : M n A B=(s*d)^3)
    (hf : F n A B p q=u^3) (hs : s≠0) (hd : d≠0) (hu : u≠0) :
    4*(h n A B s d p q/(3*u^2))^3 - 3*s*(j n A B s d p q/(9*u^3))^2 =
      s^3+4*n := by
  have he := reduced hl hm hs hd p q
  rw [hf] at he
  field_simp
  linear_combination 81*he

theorem determinant (hl : L n A B=s*d^2) (hm : M n A B=(s*d)^3) :
    4*(B+3*n-s^2*d)*(A+3*n-s^2*d)-(6*n+s^2*d)^2 = 3*s*d^2*(s^3+4*n) := by
  unfold L at hl
  unfold M at hm
  linear_combination (12*n-4*s^2*d)*hl+4*hm

#print axioms factors
#print axioms reduced
#print axioms triple
#print axioms determinant

end ThreeCubesResearch.SexticCubic
