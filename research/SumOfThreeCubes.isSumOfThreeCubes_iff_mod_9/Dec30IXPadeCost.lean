import Mathlib

/-! Two tails in a Padé determinant. -/
namespace ThreeCubesResearch.IX.Pade

open Finset

/-- Lower bound for a set of distinct offsets. -/
theorem distinct_cost (s : Finset ℕ) :
    (s.card : ℝ)*((s.card : ℝ)-1) ≤ 2 * ∑ i ∈ s, (i : ℝ) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (lt_irrefl _) (ha a h)
    have hs : s ⊆ range a := fun x hx => mem_range.mpr (ha x hx)
    have hc : (s.card : ℝ) ≤ a := by
      exact_mod_cast ((card_le_card hs).trans_eq (card_range a))
    rw [card_insert_of_notMem hn,sum_insert hn,Nat.cast_add,Nat.cast_one]
    linarith only [hc,ih]

/-- Both offsets are injective. The first records which column is used.
The second records the exponent of the escaped term. -/
theorem offsets {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hf : Set.InjOn f s) (hg : Set.InjOn g s) :
    (s.card : ℝ)^2 ≤ ∑ i ∈ s, ((f i : ℝ)+(g i : ℝ)+1) := by
  have h1 := distinct_cost (s.image f)
  have h2 := distinct_cost (s.image g)
  rw [card_image_of_injOn hf,sum_image hf] at h1
  rw [card_image_of_injOn hg,sum_image hg] at h2
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [h1,h2]

/-- The archimedean total weight of every nonzero term of the jet
determinant. The column shift j occurs twice. -/
theorem row_cost (m : ℕ) :
    (∑ i ∈ range (2*m), (i:ℝ)) - 2*∑ j ∈ range m, (j:ℝ) = (m:ℝ)^2 := by
  have h : ∀ n : ℕ, 2 * (∑ i ∈ range n, (i:ℝ)) = (n:ℝ)*((n:ℝ)-1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,Nat.cast_succ]
      linarith only [ih]
  have h1 := h (2*m)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h1
  linarith only [h1,h m]

variable {m i u v w d S : ℝ}

/-- A collision-free determinant term uses u upper, v lower and w
error columns, in the limiting normalization. -/
theorem positive
    (hm : 1/8 ≤ m) (hm' : m ≤ 3/10) (hi : 0 ≤ i) (hi' : i ≤ 1/360)
    (hw : 0 ≤ w) (hd : 1/2 ≤ d)
    (hs : S ≤ 1/20) (hc : u+v+w=m-i) :
    m^2+S*m < 3*(u^2+v^2)+d*w := by
  have hm0 : 0 ≤ m := by linarith only [hm]
  have hS := mul_le_mul_of_nonneg_right hs hm0
  have hdw := mul_le_mul_of_nonneg_right hd hw
  have hu' : 3/2*(m-i-w)^2 ≤ 3*(u^2+v^2) := by
    rw [show m-i-w=u+v by linarith only [hc]]
    linarith only [sq_nonneg (u-v)]
  rcases le_total m (3/20) with h|h
  · have h1 : 0 ≤ (1/2-3*m+3*i)*w :=
      mul_nonneg (by linarith only [h,hi]) hw
    linarith only [h1,hS,hdw,hu',sq_nonneg i,sq_nonneg w,hm,
      mul_le_mul_of_nonneg_right hi' hm0,mul_le_mul_of_nonneg_right hm hm0]
  linarith only [hS,hdw,hu',sq_nonneg (m-i-w-1/6),hm',hi',
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hm')]

#print axioms distinct_cost
#print axioms offsets
#print axioms row_cost
#print axioms positive

end ThreeCubesResearch.IX.Pade
