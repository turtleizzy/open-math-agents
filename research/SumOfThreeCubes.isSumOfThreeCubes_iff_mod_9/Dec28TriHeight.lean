import Dec28TriBase

/-! Archimedean bounds in terms of the two largest coordinates. -/
namespace ThreeCubesResearch.ThreeNorms

variable {x y z n : ℤ}

theorem Q_lower (x y : ℤ) : 3*x^2≤4*Q x y := by
  unfold Q
  nlinarith [sq_nonneg (x-2*y)]

theorem W_lower (x y z : ℤ) : 27*x^4*y^2≤64*W x y z := by
  have e : 3*x^2≤4*Q z x := by rw [show Q z x=Q x z by unfold Q;ring];exact Q_lower ..
  calc
    _ = 3*x^2*(3*y^2)*(3*x^2) := by ring
    _ ≤ 4*Q x y*(4*Q y z)*(4*Q z x) :=
      mul_le_mul (mul_le_mul (Q_lower x y) (Q_lower y z) (by positivity)
        (le_trans (by positivity) (Q_lower x y))) e (by positivity)
        (mul_nonneg (le_trans (by positivity) (Q_lower x y))
          (le_trans (by positivity) (Q_lower y z)))
    _ = _ := by unfold W;ring

def Range (n x y z : ℤ) : Prop := |z|≤|y| ∧ |y|≤|x| ∧ |n|≤3*|x|^3

theorem Range.upper (h : Range n x y z) : R n x y z ^ 2≤36*x^6 := by
  have t : |R n x y z|≤6*|x|^3 := by
    unfold R
    have a := abs_add_le (x^3) (y^3)
    have b := abs_add_le (x^3+y^3) (z^3)
    have c := abs_sub (x^3+y^3+z^3) n
    rw [abs_pow,abs_pow] at a
    rw [abs_pow] at b
    linarith [pow_le_pow_left₀ (abs_nonneg y) h.2.1 3,
      pow_le_pow_left₀ (abs_nonneg z) (h.1.trans h.2.1) 3,h.2.2]
  have e := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs,mul_pow,←pow_mul,show 3*2=6 by rfl,show |x|^6=x^6 from
    Even.pow_abs (by decide : Even 6) x] at e
  exact e

#print axioms W_lower
#print axioms Range.upper

end ThreeCubesResearch.ThreeNorms
