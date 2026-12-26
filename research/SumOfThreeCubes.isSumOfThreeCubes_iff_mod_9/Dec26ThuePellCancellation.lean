import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! A simultaneous old and new pair with identical integer sum. -/

namespace ThreeCubesResearch.Dec26ThuePellCancellation
/-- Definitionally the integer case of the project predicate. Writing its
witnesses explicitly keeps this algebra module independent of the umbrella
import in FormalConjecturesUtil. -/
abbrev represented (n : ℤ) : Prop := ∃ x y z : ℤ, n=x^3+y^3+z^3

def Compatible (p c x a : ℤ) : Prop :=
  3 * (x^2 - p^3 * a^2) = (p^3 - 1) * c^2

/-- The old and new pairs have the same sum, and keep the same rational
third coordinate after division by the denominator. -/
theorem transfer (p c x a k w : ℤ) (h : Compatible p c x a) :
    (k*(c+x))^3 + (k*(c-x))^3 + (p*w)^3 =
      p^3*((k*(c+a))^3 + (k*(c-a))^3 + w^3) := by
  unfold Compatible at h
  linear_combination 2*c*k^3*h

/-- Exact membership for a supplied point. -/
theorem transfer_iff (p c x a : ℤ) (hc : c ≠ 0) :
    (c+x)^3 + (c-x)^3 = p^3*((c+a)^3 + (c-a)^3) ↔ Compatible p c x a := by
  constructor
  · intro eqn
    have hz : (2*c) * (3*(x^2-p^3*a^2)-(p^3-1)*c^2) = 0 := by
      linear_combination eqn
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by decide) hc))
  · intro hh
    simpa using transfer p c x a 1 0 hh

theorem eisenstein_seed (p L J : ℤ) (hn : L^2 + 3*J^2 = 4*p^3) :
    Compatible p (3*J) (2*p^3-L) (2-L) := by
  unfold Compatible
  linear_combination -3*(p^3-1)*hn

/-- Integral Pell action preserves both the sum and the ratio of cube sums. -/
theorem pell_step (p c x a t r : ℤ) (h : Compatible p c x a)
    (hu : t^2-p^3*r^2=1) :
    Compatible p c (t*x+p^3*r*a) (r*x+t*a) := by
  unfold Compatible at h ⊢
  linear_combination h + 3*(x^2-p^3*a^2)*hu

theorem simultaneous {p m d x a b : ℤ}
    (h : x^2 = p^3*a^2+27*(p^3-1)*d^2) (hm : m=b^3+54*d^3+2*d*a^2) :
    represented (p^3*(27*m)) ∧ represented (27*m) := by
  constructor
  · refine ⟨9*d+x,9*d-x,3*p*b,?_⟩
    linear_combination 27*p^3*hm - 54*d*h
  · refine ⟨9*d+a,9*d-a,3*b,?_⟩
    linear_combination 27*hm

theorem example_97 :
    represented ((97:ℤ)^3*(27*3759295)) ∧ represented (27*3759295) :=
  simultaneous (d:=33) (x:=228002) (a:=166) (b:=1) (by norm_num) (by norm_num)

/-- In the residue field at seven a coefficient of either sign times two
achieves every nonzero core with a nonzero first binary-cubic variable. -/
private theorem seven_pos (r : ZMod 7) (hr : r≠0) :
    ∃ u v : ZMod 7, u≠0 ∧ 2*u^3+v^3=r := by
  fin_cases r
  · exact (hr rfl).elim
  · exact ⟨1,-1,by decide,(by decide : (2:ZMod 7)*(1)^3+(-1)^3=1)⟩
  · exact ⟨1,0,by decide,(by decide : (2:ZMod 7)*(1)^3+(0)^3=2)⟩
  · exact ⟨1,1,by decide,(by decide : (2:ZMod 7)*(1)^3+(1)^3=3)⟩
  · exact ⟨-1,-1,by decide,(by decide : (2:ZMod 7)*(-1)^3+(-1)^3=4)⟩
  · exact ⟨-1,0,by decide,(by decide : (2:ZMod 7)*(-1)^3+(0)^3=5)⟩
  · exact ⟨-1,1,by decide,(by decide : (2:ZMod 7)*(-1)^3+(1)^3=6)⟩

theorem seven (b r : ZMod 7) (hb : b=2 ∨ b= -2) (hr : r≠0) :
    ∃ u v : ZMod 7, u≠0 ∧ b*u^3+v^3=r := by
  rcases hb with rfl|rfl
  · exact seven_pos r hr
  · obtain ⟨u,v,hu,he⟩ := seven_pos r hr
    exact ⟨-u,v,neg_ne_zero.mpr hu, by linear_combination he⟩

#print axioms simultaneous
#print axioms seven
#print axioms transfer_iff

end ThreeCubesResearch.Dec26ThuePellCancellation
