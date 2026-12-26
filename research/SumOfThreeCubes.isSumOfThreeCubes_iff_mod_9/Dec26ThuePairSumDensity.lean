import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Finite algebra and the Selmer-size inequalities used in the prime pair-sum
density argument. The asymptotic averages are supplied by the cited paper. -/

namespace ThreeCubesResearch.Dec26ThuePairSumDensity

theorem coefficients_mod_nine :
    ∀ l m : ZMod 9, (l = 2 ∨ l = 5 ∨ l = 8) → m = 4 →
      let h := 27*l^3-4*m
      h=2 ∧ 2*h=4 ∧ 4*h^2=7 ∧ -16*h=4 ∧ -16*l^3*h=5 := by
  decide

theorem coefficients_mod_four :
    ∀ l m : ZMod 4, l=1 → 27*l^3-4*m=3 := by decide

/-- Count the finite groups with one element in a list of group orders. -/
def trivialCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => (if x=1 then 1 else 0) + trivialCount xs

theorem trivial_count_bound (xs : List ℕ)
    (hs : ∀ x ∈ xs, x=1 ∨ 4≤x) :
    4*xs.length ≤ xs.sum+3*trivialCount xs := by
  induction xs with
  | nil => simp [trivialCount]
  | cons x xs ih =>
    have ht := ih (fun z hz => hs z (List.mem_cons_of_mem x hz))
    have hx := hs x (List.mem_cons_self ..)
    simp only [List.length_cons, List.sum_cons, trivialCount]
    by_cases he : x=1
    · rw [if_pos he]
      omega
    · rw [if_neg he]
      omega

/-- A signed root-number change with matching strict kernels forces
complementary localization dimensions when the local images have dimension 1. -/
theorem complementary_images (k t e : ℕ) (ht : t≤1) (he : e≤1)
    (hparity : (k+t)%2 ≠ (k+e)%2) : t+e=1 := by omega

/-- If the dyadic local image has dimension at most one and the total
Selmer dimension is even, the ordinary 2-class dimension fixes the total. -/
theorem selmer_dimension (e d : ℕ) (hd : d≤1) (hparity : (e+d)%2=0) :
    e+d=e+e%2 := by omega

/-- The three conjugate points obtained from a cube root of the core
lie on this single rational line. Their divisor has elliptic trace zero. -/
theorem cubic_source_line (l c : ℚ) :
    let u := l*(3*l-c)
    let w := l^2*(3*c-9*l/2)
    w=9*l^3/2-3*l*u := by dsimp; ring

theorem cubic_source_curve (l c : ℚ) :
    let u := l*(3*l-c)
    let w := l^2*(3*c-9*l/2)
    w^2=u^3+l^3*(c^3-27*l^3/4) := by dsimp; ring

#print axioms coefficients_mod_nine
#print axioms coefficients_mod_four
#print axioms trivial_count_bound
#print axioms complementary_images
#print axioms selmer_dimension
#print axioms cubic_source_line
#print axioms cubic_source_curve

end ThreeCubesResearch.Dec26ThuePairSumDensity
