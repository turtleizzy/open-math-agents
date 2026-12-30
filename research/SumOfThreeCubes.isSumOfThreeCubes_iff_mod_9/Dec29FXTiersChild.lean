import Dec29FXTiersMoment

/-! Propagating a bound on one centered sum of child quantities
through one level of the projective partition. -/
namespace ThreeCubesResearch.FX.Tiers

open Finset

variable {α : Type*} [Fintype α]

theorem child_sum (Z M : α → ℝ) {C K u : ℝ} (hC : 0 < C)
    (hm : ∀ i, M i ≤ K * C)
    (hu : u ≤ (Fintype.card α : ℝ))
    (hz : (∑ i, (Z i - M i))^2 ≤ (Fintype.card α:ℝ) * C^2 * u) :
    ∑ i, Z i ≤ (Fintype.card α : ℝ) * ((K+1)*C) := by
  let n := (Fintype.card α : ℝ)
  have hn : 0 ≤ n := by unfold n; positivity
  have hs : (∑ i, (Z i - M i))^2 ≤ (n*C)^2 := by
    calc
      _ ≤ n * C^2 * u := hz
      _ ≤ n * C^2 * n := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by ring
  have ht : ∑ i, (Z i - M i) ≤ n*C := by
    have h := sq_le_sq.mp hs
    rw [abs_of_nonneg (mul_nonneg hn hC.le)] at h
    exact (le_abs_self _).trans h
  rw [sum_sub_distrib] at ht
  have hm' : ∑ i, M i ≤ n * (K*C) := by
    apply le_trans (sum_le_sum (s:=univ) (fun i _ => hm i))
    rw [sum_const,card_univ,nsmul_eq_mul]
  change _ ≤ n * _
  linarith only [ht,hm']

theorem child_count (Z M : α → ℝ) {C K u R : ℝ} (hC : 0 < C)
    (hm : ∀ i, M i ≤ K * C)
    (hu : u ≤ (Fintype.card α : ℝ))
    (hz : (∑ i, (Z i - M i))^2 ≤ (Fintype.card α:ℝ) * C^2 * u)
    (hp : ∀ i, 0 ≤ Z i) :
    ((univ.filter fun i => C*R < Z i).card : ℝ) * R ≤
                        (Fintype.card α:ℝ) * (K+1) := by
  let s := univ.filter fun i => C*R < Z i
  have hs : ∑ _i ∈ s, C*R ≤ ∑ i ∈ s, Z i :=
    sum_le_sum fun i hi => (mem_filter.mp hi).2.le
  have hu' : ∑ i ∈ s, Z i ≤ ∑ i, Z i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hp i)
  rw [sum_const,nsmul_eq_mul] at hs
  apply le_of_mul_le_mul_right _ hC
  calc
    _ = (s.card:ℝ)*(C*R) := by ring
    _ ≤ _ := hs.trans (hu'.trans ((child_sum Z M hC hm hu hz).trans (le_of_eq (by ring))))

#print axioms child_sum
#print axioms child_count

end ThreeCubesResearch.FX.Tiers
