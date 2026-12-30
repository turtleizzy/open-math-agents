import Dec30RNWeight

/-! Retaining a subproduct with period between two prescribed thresholds. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


variable {ι : Type} {p : ι → ℕ} [∀ i, NeZero (p i)] {s : Finset ι}
variable {D Y : ℕ} {x y z : ℤ}


variable {e : ∀ i, Trip (ZMod (p i)) → ℝ}
variable (pair : Pairwise fun i j => Nat.Coprime (p i) (p j))
variable (law : ∀ i, Law (p i) (e i))

variable {t : Finset ι} {R : ℕ}

omit [∀ i, NeZero (p i)] in
theorem medium (s : Finset ι) (h : R^2 ≤ ∏ i ∈ s, p i) (y : 0 < Y)
    (k : ∀ i ∈ s, p i * R^2 ≤ Y) : ∃ t ⊆ s, R^2 ≤ ∏ i ∈ t, p i ∧ (∏ i ∈ t, p i) ≤ Y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,h,by rw [prod_empty]; exact y⟩
  | @insert i s e ih =>
    rw [prod_insert e] at h
    by_cases b : R^2 ≤ ∏ j ∈ s, p j
    · obtain ⟨t,ts,u,v⟩ := ih b (fun j hj => k j (mem_insert_of_mem hj))
      exact ⟨t,ts.trans (subset_insert _ _),u,v⟩
    exact ⟨_,Subset.rfl,by rwa [prod_insert e],
      by rw [prod_insert e]; exact (Nat.mul_le_mul_left _ (le_of_lt (lt_of_not_ge b))).trans (k i (mem_insert_self _ _))⟩

include law in
theorem restrict (h : t ⊆ s) (v : Trip ℤ) :
    weight s e v ≤ 24^(s \ t).card * |weight t e v| := by
  rw [weight,←prod_sdiff h]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_prod]
  exact mul_le_mul_of_nonneg_right
    ((prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => (law i).abs _)).trans_eq
      (by rw [prod_const])) (abs_nonneg _)

include pair law in
theorem part_sum (h : t ⊆ s) (a : ℤ)
    (u : R^2 ≤ ∏ i ∈ t, p i) (v : (∏ i ∈ t, p i) ≤ Y) :
    (R:ℝ)*(∑ w ∈ region a Y, weight s e w) ≤ (2*(Y:ℝ))^3 * 24^s.card := by
  apply (mul_le_mul_of_nonneg_left
    (sum_le_sum fun w (_ : w ∈ region a Y) => restrict law h w)
    (Nat.cast_nonneg R)).trans
  rw [←mul_sum,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (large_sum pair law a u v) (by positivity)).trans_eq
    (by rw [mul_left_comm, ←pow_add,card_sdiff_add_card_eq_card h])

#print axioms medium
#print axioms part_sum

end
end ThreeCubesResearch.RN
