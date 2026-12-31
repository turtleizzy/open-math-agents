import Dec30LFArc

/-! Counting matched frequencies against cancellation in two orders of summation. -/
namespace ThreeCubesResearch.HA.Torus

open Finset AddChar ZMod
open scoped Classical
set_option maxHeartbeats 1400000
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]
variable {B M H L K t m i j N d r a b : ℕ}

theorem match_count (w : α → β) (f : α → β → ℕ → ℂ) (D : ℝ) (d : 0 < D)
    (e : ∀ x j, f x (w x) j=1)
    (small : ∀ y j, j < L → D*‖∑ x, f x y j‖ ≤ Fintype.card α)
    (off : ∀ x y, y ≠ w x → D*‖∑ j ∈ range L, f x y j‖ ≤ L)
    (lp : 0 < L) [Nonempty α] : D ≤ 2*(Fintype.card β:ℝ) := by
  let G (x : α) (y : β) (j : ℕ) := D*(f x y j).re
  have a (x : α) (y : β) :
      (if y=w x then D*L else 0) ≤ (∑ j ∈ range L,G x y j)+L := by
    unfold G
    rw [←mul_sum,←Complex.re_sum]
    by_cases z : y=w x
    · simp [z,e]
    rw [if_neg z]
    have u := mul_le_mul_of_nonneg_left (Complex.re_le_norm (-∑ j ∈ range L,f x y j)) d.le
    rw [Complex.neg_re,norm_neg] at u
    linarith only [u,off x y z]
  have b (y : β) (j) (v : j ∈ range L) : ∑ x, G x y j ≤ (Fintype.card α:ℝ) := by
    unfold G
    rw [←mul_sum,←Complex.re_sum]
    exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) d.le).trans (small y j (mem_range.mp v))
  have s (x : α) : D*L ≤ (∑ y,∑ j ∈ range L,G x y j)+(Fintype.card β:ℝ)*L := by
    simpa only [sum_ite_eq',mem_univ,if_true,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      using (sum_le_sum (s:=univ) fun y _ => a x y)
  have lo := sum_le_sum (s:=univ) (fun x _ => s x)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_comm] at lo
  have hi (y : β) : ∑ x, ∑ j ∈ range L,G x y j ≤ (L:ℝ)*Fintype.card α := by
    rw [sum_comm]
    simpa using sum_le_sum (b y)
  have h := sum_le_sum (s:=univ) (fun y _ => hi y)
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  have p : 0 < (Fintype.card α:ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ (show (0:ℝ)< Fintype.card α * (L:ℝ) by positivity)
  linarith only [lo,h]

#print axioms match_count

end
end ThreeCubesResearch.HA.Torus
