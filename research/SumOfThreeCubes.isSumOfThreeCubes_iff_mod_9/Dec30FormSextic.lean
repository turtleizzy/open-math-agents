import Dec30FormRoots

/-! Integral invariants on the chart with first row (n,1,0). -/
namespace ThreeCubesResearch.Form

set_option linter.unusedVariables false in
def pivot (n a b c p q r s : ℤ) : ℤ :=
  a*c*n - b^2*n - c

def K (n a b c p q r s : ℤ) : ℤ :=
  a^2*c^2 - 2*a*b^2*c + a*b*s - a*c*r + a*n*q*s - a*n*r^2 + b^4 - 2*b^2*r + 3*b*c*q -
    b*n*p*s + b*n*q*r - c^2*p + c*n*p*r - c*n*q^2 - q*s + r^2

set_option linter.unusedVariables false in
def J₀ (n a b c p q r s : ℤ) : ℤ :=
  a*b + a*n*q - b*n*p - q

set_option linter.unusedVariables false in
def J₁ (n a b c p q r s : ℤ) : ℤ :=
  a*c + 2*a*n*r + 2*b^2 - b*n*q - c*n*p - 2*r

set_option linter.unusedVariables false in
def J₂ (n a b c p q r s : ℤ) : ℤ :=
  a*n*s + 3*b*c + b*n*r - 2*c*n*q - s

set_option linter.unusedVariables false in
def J₃ (n a b c p q r s : ℤ) : ℤ :=
  b*n*s + c^2 - c*n*r

def S (n a b c p q r s : ℤ) : ℤ :=
  8*a^3*c^3 + 4*a^3*n*s^2 - 24*a^2*b^2*c^2 + 12*a^2*b*c*s - 24*a^2*b*n*r*s - 12*a^2*c^2*r -
    12*a^2*c*n*q*s + 24*a^2*c*n*r^2 - 3*a^2*s^2 + 24*a*b^4*c - 12*a*b^3*s - 12*a*b^2*c*r +
    36*a*b^2*n*q*s + 12*a*b^2*n*r^2 + 36*a*b*c^2*q + 12*a*b*c*n*p*s - 60*a*b*c*n*q*r +
    12*a*b*r*s - 12*a*c^3*p - 12*a*c^2*n*p*r + 24*a*c^2*n*q^2 + 6*a*c*q*s - 12*a*c*r^2 -
    6*a*n*p*s^2 + 18*a*n*q*r*s - 12*a*n*r^3 - 8*b^6 + 24*b^4*r - 36*b^3*c*q - 20*b^3*n*p*s -
    12*b^3*n*q*r + 12*b^2*c^2*p + 36*b^2*c*n*p*r + 12*b^2*c*n*q^2 + 12*b^2*q*s - 24*b^2*r^2 -
    24*b*c^2*n*p*q - 24*b*c*p*s + 36*b*c*q*r + 12*b*n*p*r*s - 24*b*n*q^2*s + 12*b*n*q*r^2 +
    4*c^3*n*p^2 + 24*c^2*p*r - 27*c^2*q^2 + 6*c*n*p*q*s - 12*c*n*p*r^2 + 6*c*n*q^2*r +
    n^2*p^2*s^2 - 6*n^2*p*q*r*s + 4*n^2*p*r^3 + 4*n^2*q^3*s - 3*n^2*q^2*r^2 + 4*p*s^2 -
    12*q*r*s + 8*r^3

private def cofactor (n a b c p q r s : ℤ) : ℤ :=
  -8*a^3*c^3*n^2 - 4*a^3*n^3*s^2 + 24*a^2*b^2*c^2*n^2 - 4*a^2*b*c*n^2*s + 24*a^2*b*n^3*r*s +
    16*a^2*c^3*n + 4*a^2*c^2*n^2*r + 20*a^2*c*n^3*q*s - 32*a^2*c*n^3*r^2 + 12*a^2*n^2*s^2 -
    24*a*b^4*c*n^2 + 4*a*b^3*n^2*s - 32*a*b^2*c^2*n + 4*a*b^2*c*n^2*r - 44*a*b^2*n^3*q*s -
    4*a*b^2*n^3*r^2 - 12*a*b*c^2*n^2*q - 20*a*b*c*n^3*p*s + 68*a*b*c*n^3*q*r + 28*a*b*c*n*s -
    48*a*b*n^2*r*s + 4*a*c^3*n^2*p - 12*a*c^3 + 20*a*c^2*n^3*p*r - 32*a*c^2*n^3*q^2 -
    28*a*c^2*n*r - 40*a*c*n^2*q*s + 64*a*c*n^2*r^2 - 12*a*n*s^2 + 8*b^6*n^2 + 16*b^4*c*n -
    8*b^4*n^2*r + 12*b^3*c*n^2*q + 28*b^3*n^3*p*s + 4*b^3*n^3*q*r - 32*b^3*n*s -
    4*b^2*c^2*n^2*p + 12*b^2*c^2 - 44*b^2*c*n^3*p*r - 4*b^2*c*n^3*q^2 + 40*b^2*c*n*r +
    44*b^2*n^2*q*s + 4*b^2*n^2*r^2 + 24*b*c^2*n^3*p*q - 12*b*c^2*n*q + 20*b*c*n^2*p*s -
    68*b*c*n^2*q*r - 24*b*c*s + 24*b*n*r*s - 4*c^3*n^3*p^2 + 4*c^3*n*p - 20*c^2*n^2*p*r +
    32*c^2*n^2*q^2 + 24*c^2*r + 20*c*n*q*s - 32*c*n*r^2 + 4*s^2

def D (n a b c p q r s : ℤ) : ℤ :=
  discr (J₀ n a b c p q r s) (J₁ n a b c p q r s)
    (J₂ n a b c p q r s) (-J₃ n a b c p q r s)

set_option maxHeartbeats 12000000
set_option maxRecDepth 120000

theorem syzygy (n a b c p q r s : ℤ) :
    D n a b c p q r s =
      pivot n a b c p q r s ^ 2 * S n a b c p q r s +
      K n a b c p q r s * cofactor n a b c p q r s := by
  unfold D discr J₀ J₁ J₂ J₃ pivot S K cofactor
  ring

theorem disc_of_K {n a b c p q r s : ℤ} (hk : K n a b c p q r s=0) :
    D n a b c p q r s = pivot n a b c p q r s ^ 2 * S n a b c p q r s := by
  rw [syzygy,hk,zero_mul,add_zero]

#print axioms disc_of_K

end ThreeCubesResearch.Form
