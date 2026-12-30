import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Simultaneously preserve a pair sum and one of the other two coordinates
on a tangent section of a smooth diagonal surface. -/

namespace ThreeCubesResearch.ICN.Diagonal

variable {K : Type*} [Field K]

def value (n x y z w : K) := x ^ 3 + y ^ 3 + z ^ 3 - n * w ^ 3

def polar (n a b c d x y z w : K) :=
  a ^ 2 * x + b ^ 2 * y + c ^ 2 * z - n * d ^ 2 * w

def Direction (n a b c d : K) : Prop :=
  ∃ x y z w : K, polar n a b c d x y z w = 0 ∧
    value n x y z w * (a+b) - 3 * polar n x y z w a b c d * (x+y) ≠ 0 ∧
    (value n x y z w * c - 3 * polar n x y z w a b c d * z ≠ 0 ∨
     value n x y z w * d - 3 * polar n x y z w a b c d * w ≠ 0)

private theorem off_sum {n a b c d x z w : K}
    (ht : polar n a b c d x (-x) z w = 0)
    (hs : a + b ≠ 0) (hv : z ^ 3 - n * w ^ 3 ≠ 0)
    (hw : c * w - d * z ≠ 0) :
    Direction n a b c d := by
  have h : value n x (-x) z w ≠ 0 := by
    intro he
    unfold value at he
    apply hv
    linear_combination he
  refine ⟨x,-x,z,w,ht,?_,?_⟩
  · simpa using mul_ne_zero h hs
  · by_contra! hz
    apply mul_ne_zero h hw
    linear_combination w * hz.1 - z * hz.2

theorem direction {n a b c d : K}
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hn : n ≠ 0)
    (hF : value n a b c d = 0) (hab : a ≠ 0 ∨ b ≠ 0)
    (hcd : c ≠ 0 ∨ d ≠ 0) (hex : a = b → c ^ 3 ≠ -(n * d ^ 3)) :
    Direction n a b c d := by
  by_cases hs : a + b = 0
  · have eb : b = -a := by linear_combination hs
    subst b
    have ha : a ≠ 0 := by simpa using hab
    have e : c ^ 3 = n * d ^ 3 := by
      unfold value at hF
      linear_combination hF
    have hc : c ≠ 0 := by
      intro h
      apply mul_ne_zero hn (pow_ne_zero 3 (hcd.resolve_left (not_not.mpr h)))
      rw [← e,h]
      ring
    have hd : d ≠ 0 := by
      intro h
      apply pow_ne_zero 3 hc
      rw [e,h]
      ring
    refine ⟨-(c^2),-(c^2),2*a^2,0,?_,?_,?_⟩
    · unfold polar
      ring
    · have H := mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h2) h3)
        (pow_ne_zero 4 ha)) (pow_ne_zero 3 hc)
      intro he
      unfold polar value at he
      apply H
      linear_combination he
    · by_contra! hz
      have H := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h2) h3)
        (pow_ne_zero 6 ha)) hc) hd
      unfold polar value at hz
      apply H
      linear_combination c * hz.2 - d * hz.1
  by_cases he : a = b
  · have ha : a ≠ 0 := by
      intro h
      apply hs
      rw [← he,h,zero_add]
    have hdiff : c ^ 3 - n * d ^ 3 ≠ 0 := by
      intro hz
      apply mul_ne_zero h2 (pow_ne_zero 3 ha)
      rw [← he] at hF
      unfold value at hF
      linear_combination hF - hz
    refine off_sum (x:=0) (z:=n*d^2) (w:=c^2) ?_ hs ?_ ?_
    · unfold polar
      ring
    · have hsum := sub_ne_zero.mpr (hex he)
      intro hv
      apply mul_ne_zero (mul_ne_zero hn hdiff) hsum
      linear_combination -hv
    · intro hw
      apply hdiff
      linear_combination hw
  have hq : a ^ 2 - b ^ 2 ≠ 0 := by
    intro h
    apply mul_ne_zero (sub_ne_zero.mpr he) hs
    linear_combination h
  by_cases hd : d = 0
  · have hc := hcd.resolve_right (not_not.mpr hd)
    refine off_sum (x:=n*d^2) (z:=0) (w:=a^2-b^2) ?_ hs ?_ ?_
    · unfold polar
      ring
    · simpa using mul_ne_zero hn (pow_ne_zero 3 hq)
    · simpa using mul_ne_zero hc hq
  refine off_sum (x:= -(c^2)) (z:=a^2-b^2) (w:=0) ?_ hs ?_ ?_
  · unfold polar
    ring
  · simpa using pow_ne_zero 3 hq
  · simpa using mul_ne_zero hd hq

#print axioms direction

end ThreeCubesResearch.ICN.Diagonal
