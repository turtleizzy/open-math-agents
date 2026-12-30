import Dec29ICNHesse
import Mathlib.Data.ZMod.Basic

/-! The small-prime choices and the single inert prime case. -/

namespace ThreeCubesResearch.ICN.Hesse

theorem at_two : ∀ n : ZMod 2, ∃ b : ZMod 2,
    (Y n 1 b 1 ≠ 0 ∨ Z n 1 b 1 ≠ 0) ∧ M n 1 b 1 = 1 := by
  decide

theorem at_three :
    ∀ n : ZMod 9, n ≠ 4 → n ≠ 5 →
      ∃ a c : ZMod 9, a^2=1 ∧ (c=0 ∨ c=1) ∧
          M n a 0 c = (if n=0 then 1 else -2) := by
  decide

theorem at_seven :
    ∀ n : ZMod 7, ∃ a : ZMod 7, a^2=1 ∧ Y n a 0 1 ≠ 0 ∧
       (M n a 0 1 = 1 ∨ M n a 0 1 = 2) := by
  decide

theorem local_companion_three :
    ∀ m : ZMod 9, m=1 ∨ m= -1 ∨ m=2 ∨ m= -2 →
      ∃ x y : ZMod 9, x^3+y^3=m ∧ x^3 ≠ 0 := by
  decide

theorem local_companion_seven :
    ∀ m : ZMod 7, m=1 ∨ m= -1 ∨ m=2 ∨ m= -2 →
      ∃ x y : ZMod 7, x^3+y^3=m ∧ x^3 ≠ 0 := by
  decide

variable {K : Type*} [Field K]

theorem inert_residue {a b y z x d : K}
    (h3 : (3:K) ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hx : x ≠ 0) (hd : d ≠ 0)
    (ha : d*a=x*z) (hb : d*b=x*y) :
    a ≠ 0 ∧ b ≠ 0 ∧ (a*y)^2+(a*y)*(b*z)+(b*z)^2 ≠ 0 := by
  have ha₀ : a ≠ 0 := by
    intro e
    apply mul_ne_zero hx hz
    rw [← ha,e,mul_zero]
  have hb₀ : b ≠ 0 := by
    intro e
    apply mul_ne_zero hx hy
    rw [← hb,e,mul_zero]
  have hab : a*y = b*z := by
    apply mul_left_cancel₀ hd
    linear_combination y*ha - z*hb
  refine ⟨ha₀,hb₀,?_⟩
  rw [hab]
  intro h
  apply mul_ne_zero h3 (pow_ne_zero 2 (mul_ne_zero hb₀ hz))
  linear_combination h

#print axioms at_two
#print axioms at_three
#print axioms at_seven
#print axioms local_companion_three
#print axioms local_companion_seven
#print axioms inert_residue
end ThreeCubesResearch.ICN.Hesse
