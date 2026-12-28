import Dec28EBPattern

namespace ThreeCubesResearch.QuadraticContact

local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {p w x y D R T : ℚ} {i j k : ℤ}

variable {s h b i : ℤ} {t σ a L n d : ℚ}

theorem Pattern.negative (q : Pattern p T t σ a L s h b) (ed : E d i)
    (en : E n 1) (base : L=n*(1-d))
    (out : E (d^3*(n-a^3*(p^3+1)*(d+σ)^3)) 0) : i<0 := by
  by_contra! g
  have hq := q.size
  have hl := q.constant.full ((en.high.mul (e1.high.sub (ed.lower g))).ofEq base.symm)
  have m := q.shift.after ed.high (by omega)
  have u := ((q.coefficient.pow 3).mul q.top).mul (m.pow 3)
  have hz := out.full ((ed.pow 3).high.mul (en.high.sub (u.lower (by omega))))
  omega

theorem Pattern.level (q : Pattern p T t σ a L s h b) (ed : E d i)
    (en : E n 1) (base : L=n*(1-d))
    (out : E (d^3*(n-a^3*(p^3+1)*(d+σ)^3)) 0) :
    3*b+s=i+4*h+6 ∧ (i= -h-2 ∨ i=1-h) := by
  have neg := q.negative ed en base out
  have z : E (1-d) i :=
    (ed.neg.after e1.high neg).ofEq (by ring)
  have l := q.constant.same ((en.mul z).ofEq base.symm)
  have need : E (a^3*(p^3+1)*(d+σ)^3) 1 := by
    have c := (out.div (ed.pow 3)).ofEq
      (mul_div_cancel_left₀ (n-a^3*(p^3+1)*(d+σ)^3) (pow_ne_zero 3 ed.ne))
    exact (en.minus c.high (by omega)).ofEq (by ring)
  have g := (q.coefficient.pow 3).mul q.top
  refine ⟨by omega,?_⟩
  rcases lt_trichotomy i (-h-2) with h₀|h₀|h₀
  · have j := need.same (g.mul ((ed.plus q.shift.high h₀).pow 3))
    omega
  · exact Or.inl h₀
  have j := need.same (g.mul ((q.shift.after ed.high h₀).pow 3))
  omega

theorem Pattern.impossible (q : Pattern p T t σ a L s h b)
    (en : E n 1) (base : L=n*(1-d))
    (out : E (d^3*(n-a^3*(p^3+1)*(d+σ)^3)) 0)
    (axis : E (a*(d*(d+σ)+d*t*p^2+t^2*p*(T-1))) 0)
    (cross : E (a*(p^3+1)*t*(d+t*T/p)) 0) : False := by
  have ed := order (show d≠0 by intro hz;exact out.ne (by simp [hz]))
  obtain ⟨e,a₀|a₀⟩ := q.level ed en base out
  · have eq := cross.same (double_axis q d (ed.shift a₀))
    have g := q.size
    have w := q.step
    omega
  have eq := axis.same (normal_axis q d (ed.shift a₀))
  have g := q.size
  have u := q.gap
  omega

#print axioms Pattern.impossible

end ThreeCubesResearch.QuadraticContact
