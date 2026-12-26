import Dec26InverseSquare
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Convolution at every prime, including those dividing the progression modulus. -/

namespace ThreeCubesResearch.InverseSquare
open Finset ArithmeticFunction
noncomputable section

def euler (u : ℕ → ℕ → ℝ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else n.factorization.prod u
  map_zero' := if_pos rfl

lemma euler_pos (u : ℕ → ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    euler u n = n.factorization.prod u := if_neg hn

lemma mult_euler (u : ℕ → ℕ → ℝ) : (euler u).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [euler_pos],?_⟩
  intro x y hx hy hc
  rw [euler_pos u (mul_ne_zero hx hy), euler_pos u hx, euler_pos u hy,
    Nat.factorization_mul hx hy, Finsupp.prod_add_index_of_disjoint _]
  simpa only [Nat.support_factorization] using hc.disjoint_primeFactors

lemma euler_pow (u : ℕ → ℕ → ℝ) {p : ℕ} (hp : p.Prime) (hu : u p 0 = 1) (i : ℕ) :
    euler u (p^i) = u p i := by
  rw [euler_pos u (pow_ne_zero i hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index hu]

lemma convolution_pow (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (f*g) (p^n) = ∑ ij ∈ antidiagonal n, f (p^ij.1) * g (p^ij.2) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => f x * g y),
    Nat.sum_divisors_prime_pow hp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => f (p^i) * g (p^j))]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Nat.pow_div (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hp.pos]

def lin (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | _ + 2 => 0

def linearPart (a : ℕ → ℝ) := euler fun p i => lin (a p) i

def inverseRoot (a : ℕ → ℝ) := euler fun p i => term (a p) i

lemma pow_linear (a : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    linearPart a (p^n) = lin (a p) n :=
  euler_pow (fun p i => lin (a p) i) hp rfl n

lemma pow_root (a : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    inverseRoot a (p^n) = term (a p) n :=
  euler_pow (fun p i => term (a p) i) hp (by simp [term]) n

lemma pow_root_square (a : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (inverseRoot a * inverseRoot a) (p^n) = (-a p)^n := by
  rw [convolution_pow _ _ hp]
  simp_rw [pow_root a hp]
  exact term_square _ _

lemma cancel_step (a b : ℝ) (n : ℕ) :
    (∑ ij ∈ antidiagonal (n+1), lin a ij.1 * (-b)^ij.2) =
      (a-b)*(-b)^n := by
  rw [Finset.Nat.sum_antidiagonal_succ]
  change 1 * (-b)^(n+1) + (∑ ij ∈ antidiagonal n, lin a (ij.1+1) * (-b)^ij.2) = _
  have h : (∑ ij ∈ antidiagonal n, lin a (ij.1+1) * (-b)^ij.2) = a*(-b)^n := by
    cases n with
    | zero => simp [lin]
    | succ n =>
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp [lin]
  rw [h,pow_succ]
  ring

/-- Remove exactly the Euler factors outside the modulus by a square. -/
theorem convolution (a : ℕ → ℝ) (M : ℕ) :
    let b := fun p => if p ∣ M then 0 else a p
    linearPart a * (inverseRoot b * inverseRoot b) =
      linearPart (fun p => if p ∣ M then a p else 0) := by
  intro b
  have ha : (linearPart a).IsMultiplicative := mult_euler _
  have hb : (inverseRoot b).IsMultiplicative := mult_euler _
  have hr : (linearPart (fun p => if p ∣ M then a p else 0)).IsMultiplicative := mult_euler _
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (ha.mul (hb.mul hb)) _ hr).mpr
  intro p i hp
  rw [convolution_pow _ _ hp, pow_linear _ hp]
  simp_rw [pow_linear a hp, pow_root_square b hp]
  cases i with
  | zero => simp [lin]
  | succ i =>
    rw [cancel_step]
    by_cases h : p ∣ M
    · cases i <;> simp [b,h,lin]
    · cases i <;> simp [b,h,lin]

#print axioms convolution

end
end ThreeCubesResearch.InverseSquare
