import Mathlib.Tactic

/-! Block weights in the independent model: upper Bonferroni error and the
factorial saving in the next elementary symmetric term. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset

def elementary : List ℝ → ℕ → ℝ
  | _,0 => 1
  | [],_+1 => 0
  | x::xs,k+1 => elementary xs (k+1)+x*elementary xs k

def truncation (xs : List ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ range (m+1), (-1:ℝ)^k*elementary xs k

def survival : List ℝ → ℝ
  | [] => 1
  | x::xs => (1-x)*survival xs

theorem truncation_cons (x : ℝ) (xs : List ℝ) (m : ℕ) :
    truncation (x::xs) m=(1-x)*truncation xs m+x*(-1)^m*elementary xs m := by
  induction m with
  | zero => simp [truncation,elementary]
  | succ m ih =>
    have more (ys : List ℝ) : truncation ys (m+1)=truncation ys m+(-1)^(m+1)*elementary ys (m+1) := by
      rw [truncation,sum_range_succ]; rfl
    rw [more,more,ih,elementary,pow_succ]
    ring

theorem elementary_nonneg (xs : List ℝ) (positive : ∀ x∈xs, 0≤x) (k : ℕ) :
    0≤elementary xs k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [elementary]
  | cons x xs ih =>
    have good : ∀ y∈xs, 0≤y := fun y hy => positive y (by simp [hy])
    cases k with
    | zero => simp [elementary]
    | succ k => exact add_nonneg (ih good _) (mul_nonneg (positive x (by simp)) (ih good k))

theorem model_block (xs : List ℝ) (unit : ∀ x∈xs, 0≤x ∧ x≤1) (r : ℕ) :
    survival xs≤truncation xs (2*r) ∧
    truncation xs (2*r)-survival xs≤elementary xs (2*r+1) := by
  have sign : (-1:ℝ)^(2*r)=1 := by rw [pow_mul]; norm_num
  induction xs with
  | nil =>
    have en (k : ℕ) : elementary [] k=if k=0 then 1 else 0 := by cases k <;> simp [elementary]
    simp [truncation,en,survival,Finset.sum_ite_eq']
  | cons x xs ih =>
    have good : ∀ y∈xs, 0≤y ∧ y≤1 := fun y hy => unit y (by simp [hy])
    have hx := unit x (by simp)
    obtain ⟨low,high⟩ := ih good
    have en (k) := elementary_nonneg xs (fun y hy => (good y hy).1) k
    rw [truncation_cons,sign,mul_one]
    change (1-x)*survival xs ≤ _ ∧ _-(1-x)*survival xs ≤ elementary xs (2*r+1)+x*elementary xs (2*r)
    constructor
    · linarith [mul_le_mul_of_nonneg_left low (sub_nonneg.mpr hx.2),mul_nonneg hx.1 (en (2*r))]
    · nlinarith [mul_le_mul_of_nonneg_left high (sub_nonneg.mpr hx.2),mul_nonneg hx.1 (en (2*r+1))]

private theorem bernoulli_term (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (k : ℕ) :
    a^(k+1)+(k+1:ℕ)*b*a^k ≤ (a+b)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
    simp only [Nat.cast_add,Nat.cast_one] at step ⊢
    rw [pow_succ (a+b) (k+1),pow_succ a (k+1)]
    rw [pow_succ a k] at step ⊢
    nlinarith only [step,mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)+1) (sq_nonneg b)) (pow_nonneg ha k)]

theorem factorial_bound (xs : List ℝ) (positive : ∀ x∈xs, 0≤x) (k : ℕ) :
    (k.factorial:ℝ)*elementary xs k ≤ xs.sum^k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [elementary]
  | cons x xs ih =>
    have good : ∀ y∈xs, 0≤y := fun y hy => positive y (by simp [hy])
    have hx := positive x (by simp)
    cases k with
    | zero => simp [elementary]
    | succ k =>
      have ha := List.sum_nonneg good
      have term := bernoulli_term xs.sum x ha hx k
      have h₁ := ih good (k+1)
      have h₂ := mul_le_mul_of_nonneg_left (ih good k) (mul_nonneg (by positivity : (0:ℝ)≤k+1) hx)
      rw [List.sum_cons,add_comm x]
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h₁ ⊢
      rw [elementary]
      push_cast at term
      nlinarith [h₁,h₂,term]

#print axioms model_block
#print axioms factorial_bound
end ThreeCubesResearch.SquarefreeBonferroni
