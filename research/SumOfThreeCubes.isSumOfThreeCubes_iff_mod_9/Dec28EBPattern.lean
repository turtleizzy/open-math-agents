import Dec28EBExponents

namespace ThreeCubesResearch.QuadraticContact

local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {p w x y D R T : ℚ} {i j k : ℤ}

variable {s h b : ℤ} {t σ a L : ℚ}

structure Pattern (p T t σ a L : ℚ) (s h b : ℤ) : Prop extends Shape p T s h where
  coefficient : E a b
  magnitude : E t (-h-1)
  shift : E σ (-h-2)
  constant : E L (3*b+s-4*h-5)

theorem Shape.pattern (q : Shape p T s h) (c : E a b)
    (link : t*V (p^3) (p^3-1) T=p*U (p^3) (p^3-1) T)
    (sg : 3*p*σ=t*(6*T+(p^3-1)))
    (low : L*p^3=a^3*t^6*(p^3+1)*V (p^3) (p^3-1) T) :
    Pattern p T t σ a L s h b := by
  have jt := (q.regular.mul q.uval).ofEq link.symm
  have nt := order (mul_ne_zero_iff.mp jt.ne).1
  have ht : E t (-h-1) := by
    have eq := (nt.mul q.vval).same jt
    exact nt.shift (by omega)
  have g := q.bottom.after (e6.mul q.line).high (by decide)
  have jσ := (ht.mul g).ofEq sg.symm
  have nσ := order (mul_ne_zero_iff.mp jσ.ne).2
  have jl := ((((c.pow 3).mul (ht.pow 6)).mul q.top).mul q.vval).ofEq low.symm
  have nl := order (mul_ne_zero_iff.mp jl.ne).1
  refine ⟨q,c,ht,?_,?_⟩
  · have eq := ((e3.mul q.regular).mul nσ).same jσ
    exact nσ.shift (by omega)
  have eq := (nl.mul (q.regular.pow 3)).same jl
  exact nl.shift (by omega)

theorem unit_projection {X Z : ℤ} (q : Shape p T s h) (a : ¬3∣X) (g : ¬3∣X+Z) :
    E (p*X-Z) 0 := by
  have t := q.minus.mul (integer a).high
  have hg := (integer g).neg
  push_cast at hg
  exact (hg.plus t (by decide)).ofEq (by ring)

theorem normal_axis (q : Pattern p T t σ a L s h b)
    (d : ℚ) (e : E d (1-h)) :
    E (a*(d*(d+σ)+d*t*p^2+t^2*p*(T-1))) (b-2*h-1) := by
  have m := q.shift.after e.high (by omega)
  have w := (e.mul m).plus (((e.mul q.magnitude).mul (q.regular.pow 2)).high) (by omega)
  have j := (((q.magnitude.pow 2).mul q.regular).mul q.near).high
  have g := q.size
  exact (q.coefficient.mul (w.plus j (by omega))).shift (by omega)

theorem double_axis (q : Pattern p T t σ a L s h b)
    (d : ℚ) (e : E d (-h-2)) :
    E (a*(p^3+1)*t*(d+t*T/p)) (b+s-2*h-3) := by
  have m := e.plus (((q.magnitude.mul q.line).div q.regular).high) (by omega)
  exact (((q.coefficient.mul q.top).mul q.magnitude).mul m).shift (by omega)

#print axioms Shape.pattern
#print axioms normal_axis
#print axioms double_axis

end ThreeCubesResearch.QuadraticContact
