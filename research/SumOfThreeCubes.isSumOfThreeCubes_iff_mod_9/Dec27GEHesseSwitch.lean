import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A split source with a moving linear change of coordinates. -/

namespace ThreeCubesResearch.GESwitch

theorem rotate {n x p d v : ℚ} (hs : 4*n=4*x^3+p^3-9*p*d^2)
    (hr : v*(p^3-2*x^3-n)=3*(n+x^3)) :
    4*n=4*(-(1+v)*x)^3+(v*p)^3+3*(v*p)*((2+v)*d)^2 := by
  linear_combination -v*(2+v)^2*hs/3-4*(v^2+v+1)*hr/3

variable {x u v h k n : ℤ}

theorem divisor_switch (hk : k=u^3+v^3-x^3)
    (hm : k*h=3*(u+v)*u*v) :
    ((1-h)*x)^3+(h*u-(u+v))^3+(h*v-(u+v))^3 =
      (u+v)^3-2*x^3-3*k := by
  linear_combination (3-h^3+3*h^2-3*h)*hk + (h^2-3*h+3)*hm

theorem levels (hk : k=u^3+v^3-x^3)
    (hm : k*h=3*(u+v)*u*v)
    (hn : n=(u+v)^3-2*x^3-3*k) :
    (u+v)^3=(2*h-1)*k-n ∧ x^3=(h-2)*k-n ∧
    4*n=4*x^3+(u+v)^3-9*(u+v)*(u-v)^2 ∧
    (h-2)*((u+v)^3-2*x^3-n)=3*(n+x^3) := by
  constructor
  · linear_combination hn - 2*hk - 2*hm
  constructor
  · linear_combination hn - hk - hm
  constructor
  · linear_combination 4*hn - 12*hk
  · linear_combination -(h+1)*hn + 3*hk + 3*hm

theorem integer_source (hk : k=u^3+v^3-x^3)
    (hn : n=(u+v)^3-2*x^3-3*k) (hd : k ∣ (u+v)^3-x^3) :
    ∃ a b c : ℤ, a^3+b^3+c^3=n := by
  obtain ⟨w,hw⟩ := hd
  have hm : k*(w-1)=3*(u+v)*u*v := by linear_combination -hw-hk
  exact ⟨(1-(w-1))*x, (w-1)*u-(u+v), (w-1)*v-(u+v),
    (divisor_switch hk hm).trans hn.symm⟩

theorem family (x : ℤ) :
    ∃ a b c : ℤ, a^3+b^3+c^3=(x+1)^3-2*x^3-3 :=
  integer_source (u:=x) (v:=1) (x:=x) (k:=1) (by ring) (by ring) (one_dvd _)

theorem example_hard :
    ((3472:ℤ)^3+(-2981)^3+(-2486)^3)=651 := by
  exact (divisor_switch (u:=6) (v:=5) (x:=7) (k:=-2) (h:=-495)
    (by decide) (by decide)).trans (by decide)

#print axioms rotate
#print axioms divisor_switch
#print axioms levels
#print axioms integer_source
#print axioms family
#print axioms example_hard

end ThreeCubesResearch.GESwitch
