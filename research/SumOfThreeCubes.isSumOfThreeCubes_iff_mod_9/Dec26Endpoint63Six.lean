import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A fixed residual supporting both orders of deletion from six to one. -/
namespace ThreeCubesResearch.Dec26Endpoint63Six

def A : ℤ := 17420198834817020468820033293336050470509712687451688

/-- The first two coordinates are given by numerators over d. Each has exact
reduced denominator d whenever d is positive. The third coordinate is z. -/
def Mark (n z d : ℤ) : Prop :=
  ∃ x y : ℤ, 0<x ∧ 0<y ∧ x^3+y^3+(d*z)^3=n*d^3 ∧
    (∀ e : ℤ, d ∣ e*x ↔ d ∣ e) ∧ (∀ e : ℤ, d ∣ e*y ↔ d ∣ e)

theorem mark_of_pair {x y c d j : ℤ} (z : ℤ) (hx : 0<x) (hy : 0<y) (hj : 0<j)
    (hc : x^3+y^3=c*d^3)
    (hxd : IsCoprime d x) (hyd : IsCoprime d y) (hjd : IsCoprime d j) :
    Mark (z^3+c*j^3) z d := by
  refine ⟨j*x, j*y, mul_pos hj hx, mul_pos hj hy, ?_, ?_, ?_⟩
  · linear_combination j^3*hc
  · intro e
    exact ⟨(hjd.mul_right hxd).dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩
  · intro e
    exact ⟨(hjd.mul_right hyd).dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩

theorem all_four (z : ℤ) {j : ℤ} (hj : 0<j) (h : IsCoprime 6 j) :
    let n := z^3+A*j^3
    Mark n z 6 ∧ Mark n z 3 ∧ Mark n z 2 ∧ Mark n z 1 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · exact mark_of_pair (x:=535266673052760761) (y:=1533952143580730503)
      z (by decide) (by decide) hj (by decide +kernel) (by decide) (by decide) h
  · exact mark_of_pair (x:=769669566601001360) (y:=243287281490436526)
      z (by decide) (by decide) hj (by decide +kernel) (by decide) (by decide)
      (h.of_isCoprime_of_dvd_left (by decide))
  · exact mark_of_pair (x:=210969247317876143) (y:=506543026132279313)
      z (by decide) (by decide) hj (by decide +kernel) (by decide) (by decide)
      (h.of_isCoprime_of_dvd_left (by decide))
  · exact mark_of_pair (x:=254546759189040592) (y:=97507831140963130)
      z (by decide) (by decide) hj (by decide +kernel) (by decide) (by decide)
      (h.of_isCoprime_of_dvd_left (by decide))

/-- At every bound the construction supplies a larger level in the hard class 3. -/
theorem unbounded (B : ℤ) :
    ∃ n z : ℤ, B<n ∧ n%9=3 ∧ 0<z ∧
       Mark n z 6 ∧ Mark n z 3 ∧ Mark n z 2 ∧ Mark n z 1 := by
  let z : ℤ := 1+3*((max B 0))
  refine ⟨z^3+A*1^3,z,?_,?_,?_,all_four z (j:=1) (by decide) (by decide)⟩
  · have hA : 0<A := by decide
    have hz : B < z := by unfold z; omega
    have hz' : 1 ≤ z := by unfold z; omega
    have hp : z^1 ≤ z^3 := pow_le_pow_right₀ hz' (by decide)
    rw [pow_one] at hp
    rw [one_pow,mul_one]
    omega
  · have ha : A%9=2 := by decide
    rw [one_pow,mul_one, show z^3=1+9*((max B 0)+3*(max B 0)^2+3*(max B 0)^3) by unfold z; ring]
    omega
  · unfold z; omega

end ThreeCubesResearch.Dec26Endpoint63Six

#print axioms ThreeCubesResearch.Dec26Endpoint63Six.all_four
#print axioms ThreeCubesResearch.Dec26Endpoint63Six.unbounded
