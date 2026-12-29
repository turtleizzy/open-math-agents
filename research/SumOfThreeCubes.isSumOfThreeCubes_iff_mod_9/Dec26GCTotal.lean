import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A prescribed integral total, simultaneous rational points and an integral sum.
Changing B to -B negates H and keeps Q unchanged. -/
namespace ThreeCubesResearch.Dec26GCTotal

def f (A B : ℤ) := 2*A^2-B^2
def n (A B : ℤ) := A^6+6*B^2*(f A B)^2
def den (A B : ℤ) := (A+B)*(2*A+B)

theorem integral_point (A B : ℤ) :
    (A^2-B^2)^3+(2*B^2-3*A^2)^3+(3*A^2-B^2)^3 = n A B ∧
    (A^2-B^2)+(2*B^2-3*A^2)+(3*A^2-B^2) = A^2 := by
  unfold n f
  constructor <;> ring

theorem rational_point (A B : ℤ) :
    (-A^3)^3+(A^3+B*f A B)^3+(A^3-B*f A B)^3 = n A B*A^3 ∧
    (-A^3)+(A^3+B*f A B)+(A^3-B*f A B) = A^2*A := by
  unfold n
  constructor <;> ring

/-- Homogeneous complements at denominator (A+B)(2A+B). -/
def u (A B : ℤ) := (f A B)^2
def v (A B : ℤ) := -2*B*(A+B)^3
def w (A B : ℤ) := B*(2*A+B)^3

theorem translated_point (A B : ℤ) :
    (A^2*den A B-u A B)^3+(A^2*den A B-v A B)^3+
      (A^2*den A B-w A B)^3 = n A B*(den A B)^3 ∧
    u A B+v A B+w A B=2*A^2*den A B := by
  unfold u v w den n f
  constructor <;> ring

/-- On y² = x³+(A²x-B²f²)² the two points have abscissas
X = 2f² and x = B²f²/A². These are the cleared slope, abscissa
and ordinate identities for the sum of the two marks. -/
theorem addition (A B : ℤ) :
    let g := f A B
    let X := 2*g^2
    let Y := -3*g^3
    let x := B^2*g^2
    let y := B^3*g^3
    let m := -(3*A^3+B^3)
    let s := 2*B^2*den A B
    let t := B^2*(w A B-v A B)
    A^2*X-x=g^3 ∧
    A^3*Y-y=m*(A^2*X-x) ∧
    A^2*s=m^2-A^6-A^2*X-x ∧
    A*t=m*(X-s)-A*Y := by
  dsimp only [w, v, den, f]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

private theorem shift {a b : ℤ} (h : IsCoprime a b) (t : ℤ) :
    IsCoprime a (b+t*a) := by
  obtain ⟨x, y, eqn⟩ := h
  exact ⟨x-t*y, y, by linear_combination eqn⟩

private theorem coprime_sq {a b : ℤ} (h : IsCoprime a b) : IsCoprime (a^2) b := by
  rw [sq]
  exact h.mul_left h

theorem exact_denominators (A B : ℤ) (h : IsCoprime A B) (ho : IsCoprime 2 B) :
    IsCoprime A (A^3+B*f A B) ∧
    IsCoprime (den A B) (A^2*den A B-u A B) ∧
    IsCoprime A (den A B) := by
  have h1 : IsCoprime A (A+B) := by
    convert shift h 1 using 1; ring
  have h2 : IsCoprime A (2*A+B) := by
    convert shift h 2 using 1; ring
  have ht : IsCoprime 2 (2*A+B) := by
    convert shift ho A using 1; ring
  have hs : IsCoprime (A+B) (f A B) := by
    convert shift (coprime_sq h1).symm (A-B) using 1
    unfold f
    ring
  have hd : IsCoprime (2*A+B) (f A B) := by
    have hz : IsCoprime (-1 : ℤ) (2*A+B) := ⟨-1,0,by ring⟩
    convert shift ((hz.mul_left (ht.mul_left (coprime_sq h2))).symm) (2*A-B) using 1
    unfold f
    ring
  have hf : IsCoprime A (f A B) := by
    have hz : IsCoprime (-1 : ℤ) A := ⟨-1,0,by ring⟩
    convert shift ((hz.mul_left (coprime_sq h.symm)).symm) (2*A) using 1
    unfold f
    ring
  refine ⟨?_, ?_, h1.mul_right h2⟩
  · convert shift (h.mul_right hf) (A^2) using 1; ring
  · have hz : IsCoprime (-1 : ℤ) (den A B) := ⟨-1,0,by ring⟩
    have hc : IsCoprime (den A B) (f A B) := hs.mul_left hd
    convert shift ((hz.mul_left (coprime_sq hc.symm)).symm) (A^2) using 1
    unfold u
    ring

theorem no_two_mod_five (x : ZMod 5) : x^3+(9*x-17^2)^2 ≠ 0 := by
  decide +revert

theorem split_mod_thirty_seven :
    (∀ x : ZMod 37, x^3+(9*x-17^2)^2=(x-9)*(x-25)*(x-33)) ∧
    (28*9 : ZMod 37)=17^2 ∧ (23 : ZMod 37)=2*17^2 ∧
    (19 : ZMod 37)=2*(3+1)*(2*3+1) ∧
    (∀ y : ZMod 37, y^2≠28-33 ∧ y^2≠23-25 ∧ y^2≠19-25) ∧
    (15^2 : ZMod 37)=28-25 ∧ (8^2 : ZMod 37)=23-33 := by
  decide

end ThreeCubesResearch.Dec26GCTotal

#print axioms ThreeCubesResearch.Dec26GCTotal.integral_point
#print axioms ThreeCubesResearch.Dec26GCTotal.rational_point
#print axioms ThreeCubesResearch.Dec26GCTotal.translated_point
#print axioms ThreeCubesResearch.Dec26GCTotal.addition
#print axioms ThreeCubesResearch.Dec26GCTotal.exact_denominators
#print axioms ThreeCubesResearch.Dec26GCTotal.no_two_mod_five
#print axioms ThreeCubesResearch.Dec26GCTotal.split_mod_thirty_seven
