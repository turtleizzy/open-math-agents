module

public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Mixed secants and tangent denominators at flex reductions of the boundary. -/

namespace ThreeCubesResearch.FlexPrimeSecant
variable {K : Type*} [Field K]

private theorem flex_pair {a b x y : K} (h : a^3+b^3=0) (hh : a≠0 ∨ b≠0)
    (p : a^2*x+b^2*y=0) : x^3+y^3=0 := by
  have hb : b≠0 := by
    intro he
    rcases hh with h1|h2
    · apply h1
      simpa [he] using h
    · exact h2 he
  have hc : a^3 = -b^3 := by linear_combination h
  have hep : (a^2*x)^3=(-b^2*y)^3 :=
    congrArg (fun t : K => t^3) (show a^2*x=(-b^2*y) by linear_combination p)
  have he : a^6=b^6 := by
    calc
      a^6=(a^3)^2 := by ring
      _=(-b^3)^2 := by rw [hc]
      _=b^6 := by ring
  apply (mul_eq_zero.mp (show b^6*(x^3+y^3)=0 by
    linear_combination hep-x^3*he)).resolve_left (pow_ne_zero _ hb)

/-- A boundary flex cannot have an affine point on its tangent plane when
the target fails to be a cube in the residue field. -/
public theorem nonzero_polar {a b c x y z e n : K}
    (hp : a^3+b^3+c^3=0) (primitive : a≠0 ∨ b≠0 ∨ c≠0) (flex : a*b*c=0)
    (hq : x^3+y^3+z^3=n*e^3) (finite : e≠0) (noncube : ∀ t : K, t^3≠n) :
    a^2*x+b^2*y+c^2*z ≠ 0 := by
  have nc (q : K) (eq : q^3=n*e^3) : False := by
    apply noncube (q/e)
    rw [div_pow, div_eq_iff (pow_ne_zero 3 finite)]
    exact eq
  intro p
  rcases mul_eq_zero.mp flex with hc|hc
  · rcases mul_eq_zero.mp hc with ha|hb
    · subst a
      simp only [zero_pow (by decide : 3≠0), zero_pow (by decide : 2≠0), zero_mul,
        zero_add, ne_eq, not_true_eq_false, false_or] at hp primitive p
      exact nc x (by linear_combination hq - flex_pair hp primitive p)
    · subst b
      simp only [zero_pow (by decide : 3≠0), zero_pow (by decide : 2≠0), zero_mul,
        add_zero, ne_eq, not_true_eq_false, false_or] at hp primitive p
      exact nc y (by linear_combination hq - flex_pair hp primitive p)
  · subst c
    simp only [zero_pow (by decide : 3≠0), zero_pow (by decide : 2≠0), zero_mul,
      add_zero, ne_eq, not_true_eq_false, or_false] at hp primitive p
    exact nc z (by linear_combination hq - flex_pair hp primitive p)

public theorem all_flex_seven : ∀ a b c : ZMod 7, a^3+b^3+c^3=0 → a*b*c=0 := by decide +kernel
public theorem all_flex_thirteen : ∀ a b c : ZMod 13, a^3+b^3+c^3=0 → a*b*c=0 := by decide +kernel
public theorem noncube_seven : ∀ t : ZMod 7, t^3 ≠ 114 := by decide +kernel
public theorem noncube_thirteen : ∀ t : ZMod 13, t^3 ≠ 114 := by decide +kernel

/-- Integral specializations at 7 and 13 reduce to the same field statement. -/
public theorem polar_114_seven {a b c x y z e : ZMod 7}
    (hp : a^3+b^3+c^3=0) (hp' : a≠0 ∨ b≠0 ∨ c≠0)
    (hq : x^3+y^3+z^3=114*e^3) (he : e≠0) : a^2*x+b^2*y+c^2*z≠0 :=
by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact nonzero_polar (K:=ZMod 7) (a:=a) (b:=b) (c:=c) (x:=x) (y:=y) (z:=z)
    (e:=e) (n:=114) hp hp' (all_flex_seven a b c hp) hq he noncube_seven

public theorem polar_114_thirteen {a b c x y z e : ZMod 13}
    (hp : a^3+b^3+c^3=0) (hp' : a≠0 ∨ b≠0 ∨ c≠0)
    (hq : x^3+y^3+z^3=114*e^3) (he : e≠0) : a^2*x+b^2*y+c^2*z≠0 :=
by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact nonzero_polar (K:=ZMod 13) (a:=a) (b:=b) (c:=c) (x:=x) (y:=y) (z:=z)
    (e:=e) (n:=114) hp hp' (all_flex_thirteen a b c hp) hq he noncube_thirteen

end ThreeCubesResearch.FlexPrimeSecant
