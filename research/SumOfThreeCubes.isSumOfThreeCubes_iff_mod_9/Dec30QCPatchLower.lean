import Dec30QCPatchSeed

/-! The large-denominator case gives many admissible indices over the full interval. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Finset
variable {Z X s i j k n d N r g q p a b M H : ℕ} {x y : ℝ} {c t u : ℤ}

theorem small_col (z : 1 ≤ Z) (pk : 0 < k) (h : r ≤ k/(2*Z^6)) : r < k := by
  have w := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*Z^6)).mp h
  have d := one_le_pow₀ z (n:=6)
  have a := (Nat.mul_le_mul_left r (show 2 ≤ 2*Z^6 by omega)).trans w
  omega

theorem lower (z : 4 ≤ Z) (no : ¬Quick x Z) : Z^89 ≤ 4*(indices x Z).card := by
  obtain ⟨k,c,m⟩ := mesh (by omega) no (s:=1) (by decide) (one_le_pow₀ (by omega))
  rw [Nat.cast_one,one_mul] at m
  have pk := (Nat.zero_le _).trans_lt m.low
  have pz : 0 < Z := by omega
  let J := range (Z^95/(2*k)+1)
  let T := range (k/(2*Z^6)+1)
  have h (l : ℕ × ℕ) (u : l ∈ J ×ˢ T) :
      ∃ i ∈ indices x Z, Z^93+l.1*k ≤ i ∧ i < Z^93+l.1*k+k ∧
        ((k:ℤ) ∣ i*c-l.2) :=
    m.exists_at z (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp u).1))
      (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp u).2))
  choose! f g a b d using h
  have hc : (J ×ˢ T).card ≤ (indices x Z).card := by
    apply card_le_card_of_injOn f g
    intro l u r v e
    have w := d l u
    rw [e] at w
    apply Prod.ext
    · have t := a l u
      have y := b l u
      rw [e] at t y
      have h := a r v
      have j := b r v
      apply Nat.eq_of_mul_eq_mul_right pk
      rcases lt_trichotomy l.1 r.1 with lt | eq | gt
      · have m := Nat.mul_le_mul_right k (show l.1+1 ≤ r.1 by omega)
        rw [add_mul,one_mul] at m
        omega
      · rw [eq]
      · have m := Nat.mul_le_mul_right k (show r.1+1 ≤ l.1 by omega)
        rw [add_mul,one_mul] at m
        omega
    · exact distinct_small (small_col pz pk (Nat.le_of_lt_succ
        (mem_range.mp (mem_product.mp u).2))) (small_col pz pk (Nat.le_of_lt_succ
        (mem_range.mp (mem_product.mp v).2))) w (d r v)
  rw [card_product] at hc
  apply le_trans _ (Nat.mul_le_mul_left 4 hc)
  have j : Z^95 ≤ J.card*(2*k) := by
    unfold J
    rw [card_range]
    exact ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*k)).mp (Nat.lt_succ_self _)).le
  have t : k ≤ T.card*(2*Z^6) := by
    unfold T
    rw [card_range]
    exact ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*Z^6)).mp (Nat.lt_succ_self _)).le
  apply le_of_mul_le_mul_right _ (show 0 < Z^6*k by positivity)
  calc
    Z^89*(Z^6*k) = Z^95*k := by ring
    _ ≤ _ := (Nat.mul_le_mul j t).trans_eq (by ring)

#print axioms lower

end
end Patch

end ThreeCubesResearch.QC
