import Dec29FXAllDirection

/-! A finite lower bound for the number of different directions
retained after the overlap count. -/
namespace ThreeCubesResearch.FX.AllMetric
open Finset

variable {α β : Type*} [DecidableEq β]

def incid (A : Finset β) (x : β) : ℝ := if x ∈ A then 1 else 0

theorem incid_sum {A U : Finset β} (h : A ⊆ U) :
    ∑ x ∈ U, incid A x = (A.card:ℝ) := by
  rw [←sum_subset h]
  · simp [incid]
  · intro x _ hx
    simp [incid,hx]

theorem overlap (s : Finset α) (A : α → Finset β) :
    (∑ i ∈ s, ((A i).card:ℝ))^2 ≤
        ((s.biUnion A).card:ℝ) *
                ∑ i ∈ s, ∑ j ∈ s, ((A i ∩ A j).card:ℝ) := by
  let U := s.biUnion A
  let m := fun x => ∑ i ∈ s, incid (A i) x
  have hs (i : α) (hi : i ∈ s) : A i ⊆ U := fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  have he : ∑ i ∈ s, ((A i).card:ℝ) = ∑ x ∈ U, m x := by
    unfold m
    rw [sum_comm]
    exact sum_congr rfl (fun i hi => (incid_sum (hs i hi)).symm)
  have he' : ∑ i ∈ s, ∑ j ∈ s, ((A i ∩ A j).card:ℝ) = ∑ x ∈ U, m x^2 := by
    unfold m
    simp_rw [pow_two,sum_mul,mul_sum]
    rw [sum_comm (s:=U)]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm (s:=U)]
    apply sum_congr rfl
    intro j _
    have h : A i ∩ A j ⊆ U := inter_subset_left.trans (hs i hi)
    rw [←incid_sum h]
    apply sum_congr rfl
    intro x _
    by_cases ha : x ∈ A i <;> by_cases hb : x ∈ A j <;> simp [incid,ha,hb]
  rw [he,he']
  simpa [U] using sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) m

theorem directions_lower (s : Finset α) (A : α → Finset β)
    {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < T)
    (hs : a*T ≤ ∑ i ∈ s, ((A i).card:ℝ))
    (hs' : ∑ i ∈ s, ∑ j ∈ s, ((A i ∩ A j).card:ℝ) ≤ b*T) :
    (a^2/b)*T ≤ ((s.biUnion A).card:ℝ) := by
  apply le_of_mul_le_mul_right _ (mul_pos hb ht)
  calc
    _ = (a*T)^2 := by field_simp
    _ ≤ _ := pow_le_pow_left₀ (mul_pos ha ht).le hs 2
    _ ≤ _ := overlap s A
    _ ≤ _ := mul_le_mul_of_nonneg_left hs' (by positivity)

#print axioms overlap
#print axioms directions_lower

end ThreeCubesResearch.FX.AllMetric
