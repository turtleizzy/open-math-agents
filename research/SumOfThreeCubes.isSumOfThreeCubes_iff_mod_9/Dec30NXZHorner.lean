import Mathlib

/-! Exact signed positivity tests for univariate integer polynomials by Horner evaluation. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Cubic42

def horner (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::l => a+x*horner x l

def alternate : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | a::b::l => a::(-b)::alternate l

theorem flip (x : ℤ) (v : List ℤ) :
    horner (-x) v=horner x (alternate v) := by
  induction v using alternate.induct with
  | case1 => rfl
  | case2 a => simp [alternate,horner]
  | case3 a b l ih =>
    simp only [alternate,horner,ih]
    ring

def good (m : ℤ) : List ℤ → Bool
  | [] => true
  | a::v => decide (0<horner m (a::v)) && good m v

theorem larger {m x : ℤ} (hm : 0 ≤ m) (hx : m≤x) {v : List ℤ} (h : good m v) :
    0≤horner m v ∧ horner m v≤horner x v := by
  induction v with
  | nil => simp [horner]
  | cons a l ih =>
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨p,q⟩ := ih h.2
    exact ⟨h.1.le,add_le_add_right (mul_le_mul hx q p (hm.trans hx)) _⟩

theorem both {m x : ℤ} (hm : 0 ≤ m) (hx : m≤|x|) {a : ℤ} {v : List ℤ}
    (h : good m (a::v)) (k : good m (alternate (a::v))) : 0<horner x (a::v) := by
  have q {v : List ℤ} (hv : v≠[]) (p : good m v) : 0<horner |x| v := by
    have l := (larger hm hx p).2
    cases v with
    | nil => contradiction
    | cons a v =>
      simp only [good,Bool.and_eq_true,decide_eq_true_eq] at p
      exact p.1.trans_le l
  rcases le_or_gt 0 x with i|i
  · simpa [abs_of_nonneg i] using q (by simp) h
  have r := q (by cases v <;> simp [alternate]) k
  rw [← flip,abs_of_neg i,neg_neg] at r
  exact r

#print axioms both
end Cubic42

end ThreeCubesResearch.NX
