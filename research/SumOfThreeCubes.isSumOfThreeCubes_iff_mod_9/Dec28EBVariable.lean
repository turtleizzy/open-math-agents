import Dec28EBMoments
import Dec28EBSingular

namespace ThreeCubesResearch.QuadraticContact

local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {a p σ t u d : ℚ} {x z n : ℤ}

structure Output (n x z : ℤ) (a p σ t u d : ℚ) : Prop where
  reg : a ≠ 0
  ratio : p ≠ 0
  integral : 0 ≤ v p
  top : p^3+1 ≠ 0
  constant : low p t u ≠ 0
  form : Param p t u σ
  level : a^3*low p t u = (n:ℚ)*(1-d)
  axis : (x:ℚ)=a*(d^2+(σ+t*p^2)*d+(-p*t^2+p^2*u))
  other : (z:ℚ)=a*(p*d^2+(p*σ-t)*d+(-p^2*t^2-u))
  rem : E (d^3*((n:ℚ)-a^3*(p^3+1)*(d+σ)^3)) 0

theorem Output.variable_excluded (o : Output n x z a p σ t u d)
    (en : E (n:ℚ) 1) (nx : ¬3∣x) (np : ¬3∣x+z) (nt : t≠0) : False := by
  obtain ⟨f,v₁,j,l⟩ := o.form.relation o.ratio o.top nt o.constant
  obtain ⟨s,h,q⟩ := shape o.ratio o.integral o.top v₁ f
  have r := q.pattern (L:=a^3*low p t u) (order o.reg) j (o.form.sigma o.top nt)
    (by linear_combination a^3*l)
  apply r.impossible en o.level o.rem
  · apply (integer nx).ofEq
    rw [o.axis]
    linear_combination -a*p*(from_off p t u nt)
  apply (unit_projection q nx np).ofEq
  have g := from_off p t u nt
  rw [o.axis,o.other]
  apply mul_left_cancel₀ o.ratio
  rw [show p*(a*(p^3+1)*t*(d+t*off p t u/p)) =
      a*(p^3+1)*t*(p*d+t*off p t u) by field_simp [o.ratio]]
  linear_combination -a*(p^3+1)*g

#print axioms Output.variable_excluded

end ThreeCubesResearch.QuadraticContact
