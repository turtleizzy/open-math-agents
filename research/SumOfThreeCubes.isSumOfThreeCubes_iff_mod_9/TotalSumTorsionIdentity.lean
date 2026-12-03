import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Transfer from integral pair products in a total-sum plane, and the
explicit integer family arising from its rational nine-torsion. -/
namespace ThreeCubesResearch.TotalSumTorsionIdentity
open Polynomial SumOfThreeCubes

def L {R : Type*} [CommRing R] (a b : R) := a^3-3*a^2*b+b^3
def D {R : Type*} [CommRing R] (a b : R) := 2*a*b*(a-b)
def N {R : Type*} [CommRing R] (a b : R) := (L a b)^3-3*(D a b)^3
def first {R : Type*} [CommRing R] (a b : R) := -a^3+a^2*b-2*a*b^2+b^3
def second {R : Type*} [CommRing R] (a b : R) := a^3-3*a^2*b+2*a*b^2-b^3
def third {R : Type*} [CommRing R] (a b : R) := a^3-a^2*b+b^3

theorem coordinates {R : Type*} [CommRing R] (a b : R) :
    first a b+second a b+third a b=L a b ∧
    (first a b)^3+(second a b)^3+(third a b)^3=N a b := by
  unfold first second third N L D
  constructor <;> ring

theorem represents (k a b : ℤ) : IsSumOfThreeCubes (k^3*N a b) := by
  refine ⟨k*first a b,k*second a b,k*third a b,?_⟩
  linear_combination -k^3*(coordinates a b).2

theorem tate {R : Type*} [CommRing R] (a b c s k : R) (sum : a+b+c=2*s)
    (prod : a*b*c=k) :
    let u := -b*c
    let v := b*u
    v^2-2*s*u*v-k*v=u^3 := by
  dsimp
  linear_combination (b^3*c^2)*sum-(b^2*c)*prod

private theorem integer_coordinate (a b c : ℚ) (s ab ac : ℤ)
    (sum : a+b+c=s) (h1 : a*b=ab) (h2 : a*c=ac) : ∃ A : ℤ, a=A := by
  let f : ℤ[X] := X^2+C (-s)*X+C (ab+ac)
  have mon : f.Monic := by unfold f;monicity!
  have hr : aeval a f=0 := by simp [f];linear_combination a*sum-h1-h2
  obtain ⟨A,h,_⟩ := exists_integer_of_is_root_of_monic mon hr
  exact ⟨A,h⟩

theorem integral_pair_products (a b c : ℚ) (s ab ac bc : ℤ) (sum : a+b+c=s)
    (h1 : a*b=ab) (h2 : a*c=ac) (h3 : b*c=bc) :
    ∃ A B C : ℤ, a=A ∧ b=B ∧ c=C := by
  obtain ⟨A,eA⟩ := integer_coordinate a b c s ab ac sum h1 h2
  obtain ⟨B,eB⟩ := integer_coordinate b a c s ab bc (by linarith) (by rw [mul_comm,h1]) h3
  obtain ⟨C,eC⟩ := integer_coordinate c a b s ac bc (by linarith) (by rw [mul_comm,h2])
    (by rw [mul_comm,h3])
  exact ⟨A,B,C,eA,eB,eC⟩

theorem kubert_shift (t x y : ℚ) :
    let c := t^2*(t-1)
    let b := c*(t^2-t+1)
    let X := x+c
    let Y := y+(t^2-1)*x+b-c
    Y^2+(1-c)*X*Y-b*Y-X^3+b*X^2=
      y^2-(t^3-3*t^2+1)*x*y-(t*(t-1))^3*y-x^3 := by
  dsimp
  ring

theorem example_219 : N (2:ℤ) 1= -219 ∧ first (2:ℤ) 1= -7 ∧
    second (2:ℤ) 1= -1 ∧ third (2:ℤ) 1=5 := by decide

theorem nonsymmetric_73 :
    ∀ x y : ZMod 73, 2*x^3+y^3=0 → x=0 ∧ y=0 := by decide +kernel

theorem congruent_example (a : ℤ) (h : 73^2∣a-2) : 73∣N a 1 ∧ ¬73^2∣N a 1 := by
  have H : (a:ZMod (73^2))=2 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-2) (73^2)).mpr h
    push_cast at this; exact sub_eq_zero.mp this
  have Z : ((N a 1:ℤ):ZMod (73^2))= -219 := by unfold N L D;push_cast;rw [H];norm_num
  have d : (73:ℤ)^2∣N a 1+219 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (73^2)).mp
    push_cast;rw [Z];ring
  obtain ⟨k,hk⟩ := d
  have val : N a 1=5329*k-219 := by linarith
  rw [val]
  constructor
  · exact ⟨73*k-3,by ring⟩
  · rintro ⟨j,hj⟩
    omega

end ThreeCubesResearch.TotalSumTorsionIdentity
#print axioms ThreeCubesResearch.TotalSumTorsionIdentity.coordinates
#print axioms ThreeCubesResearch.TotalSumTorsionIdentity.represents
#print axioms ThreeCubesResearch.TotalSumTorsionIdentity.tate
#print axioms ThreeCubesResearch.TotalSumTorsionIdentity.integral_pair_products
#print axioms ThreeCubesResearch.TotalSumTorsionIdentity.kubert_shift
#print axioms ThreeCubesResearch.TotalSumTorsionIdentity.example_219
#print axioms ThreeCubesResearch.TotalSumTorsionIdentity.nonsymmetric_73
#print axioms ThreeCubesResearch.TotalSumTorsionIdentity.congruent_example
