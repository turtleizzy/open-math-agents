import Dec28SpinSupply
import ResidualPadic
import Dec27CRGreedyLift
import Dec27IDGridLift

/-! A binary cubic and an integral translate whose cubeness suffices. -/
namespace ThreeCubesResearch.BinaryRoot

open SumOfThreeCubes

variable {n t q b r l : ℤ}

def basic (q r : ℤ) := q^2+q*r-r^2
def binary (q r : ℤ) := r^3-3*q*r^2+5*q^3
def rem (q r l : ℤ) :=
  binary q r - 3*l*basic q r ^ 2 - 3*l^2*r^3*basic q r - l^3*r^6

def first (q b r l : ℤ) := b*(basic q r+l*r^3)

theorem core (q r : ℤ) :
    q^5*(q+3*r) = basic q r ^ 3 + r^3*binary q r := by
  unfold basic binary
  ring

theorem shift (q r l : ℤ) :
    q^5*(q+3*r) = (basic q r+l*r^3)^3+r^3*rem q r l := by
  unfold rem
  linear_combination core q r

@[simp] theorem rem_zero (q r : ℤ) : rem q r 0=binary q r := by simp [rem]

/-- The representation retains the two auxiliary prime factors. -/
structure Chart (n m q b r t : ℤ) : Prop where
  eq : n=t^3+b^3*q^5*(q+3*r)
  unit : IsCoprime (m*b*q) r
  third : ¬3∣m*b*q
  small : (r ≡ -q [ZMOD 3] ∧ ¬9∣n) ∨ (3∣r ∧ 9∣n)
  marks : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ m*b*q →
    (q:ZMod p)=0 ∨ (r:ZMod p)= -q ∨ (3*(r:ZMod p)= -q ∧ p≠5)

theorem eq_of_chart (h : n=t^3+b^3*q^5*(q+3*r)) (l : ℤ) :
    n=t^3+first q b r l ^ 3+(b*r)^3*rem q r l := by
  unfold first
  linear_combination h + b^3*shift q r l

theorem solve (h : n=t^3+b^3*q^5*(q+3*r)) {w : ℤ} (hr : rem q r l=w^3) :
    IsSumOfThreeCubes n := by
  refine ⟨t,first q b r l,b*r*w,?_⟩
  rw [eq_of_chart h l,hr,mul_pow (b*r) w]

#print axioms core
#print axioms solve

end ThreeCubesResearch.BinaryRoot
