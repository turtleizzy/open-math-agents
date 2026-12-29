import Dec29FXLogSupport

/-! The finite selection step in Dec29FXCritical.md, with conditional
probabilities scaled by equal numbers of children and grandchildren.
Take the small probability parameter to be 1/w². -/

namespace ThreeCubesResearch.FX.Critical
open Finset

variable {α ι : Type*} [Fintype ι]
  {Ω S I Z : Finset α} {w d k : ℕ} {f : α → ℕ}

def high (Ω : Finset α) (w d : ℕ) (f : α → ℕ) :=
  Ω.filter (fun x => d < w*f x)

theorem high_count (dp : 0<d)
    (h : w^2*(∑ x ∈ Ω, f x) ≤ k*Ω.card*d) :
    w*(high Ω w d f).card ≤ k*Ω.card := by
  let A := high Ω w d f
  have t : A ⊆ Ω := filter_subset _ _
  have p : A.card*d ≤ w*(∑ x ∈ Ω, f x) := by
    calc
      _ = ∑ _x ∈ A, d := by simp
      _ ≤ ∑ x ∈ A, w*f x := sum_le_sum fun x hx => ((mem_filter.mp hx).2).le
      _ ≤ ∑ x ∈ Ω, w*f x := sum_le_sum_of_subset t
      _ = _ := (mul_sum ..).symm
  apply Nat.le_of_mul_le_mul_right _ dp
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left w p).trans (by simpa [pow_two,mul_assoc] using h)

theorem future_count {F : α → ι → ℕ} (dp : 0<d)
    (h : ∀ i : ι, w^2*(∑ x ∈ Ω, F x i) ≤ Ω.card*d) :
    w*(high Ω w d (fun x => ∑ i, F x i)).card ≤ Fintype.card ι*Ω.card := by
  apply high_count dp
  rw [sum_comm,mul_sum]
  exact (sum_le_sum fun i _ => h i).trans (by simp [mul_assoc])

variable [DecidableEq α]

def retained (S I Z U : Finset α) := S \ (I ∪ Z ∪ U)

theorem retain_half {U : Finset α} (wp : 0<w)
    (instant : w*I.card ≤ Ω.card)
    (last : w^2*Z.card ≤ Ω.card)
    (unhealthy : w*U.card ≤ k*Ω.card)
    (success : 2*(k+2)*Ω.card ≤ w*S.card) :
    S.card ≤ 2*(retained S I Z U).card := by
  let A := I ∪ Z ∪ U
  have l : w*Z.card ≤ Ω.card := by
    exact (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2≠0) w)).trans last
  have st : w*A.card ≤ (k+2)*Ω.card := by
    have g := (card_union_le (I ∪ Z) U).trans
      (Nat.add_le_add_right (card_union_le I Z) _)
    calc
      _ ≤ w*(I.card+Z.card+U.card) := Nat.mul_le_mul_left w g
      _ ≤ Ω.card+Ω.card+k*Ω.card := by
        rw [mul_add,mul_add]
        exact Nat.add_le_add (Nat.add_le_add instant l) unhealthy
      _ = _ := by ring
  have i : (S ∩ A).card ≤ A.card := card_le_card inter_subset_right
  have h : 2*(S ∩ A).card ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left _ wp
    calc
      _ = 2*(w*(S ∩ A).card) := by ring
      _ ≤ 2*((k+2)*Ω.card) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ i).trans st)
      _ ≤ _ := by rw [←mul_assoc]; exact success
  have c := card_sdiff_add_card_inter S A
  change S.card ≤ 2*(S\A).card
  omega

theorem choose_children {F : α → ι → ℕ} (wp : 0<w) (dp : 0<d)
    (instant : w*I.card ≤ Ω.card)
    (last : w^2*Z.card ≤ Ω.card)
    (future : ∀ i : ι, w^2*(∑ x ∈ Ω, F x i) ≤ Ω.card*d)
    (success : 2*(Fintype.card ι+2)*Ω.card ≤ w*S.card) (eligible : S ⊆ Ω) :
    ∃ C : Finset α, S.card ≤ 2*C.card ∧ ∀ x ∈ C,
      x ∈ Ω ∧ x ∈ S ∧ x ∉ I ∧ x ∉ Z ∧ w*(∑ i, F x i) ≤ d := by
  let U := high Ω w d (fun x => ∑ i, F x i)
  refine ⟨retained S I Z U, retain_half wp instant last (future_count dp future) success,?_⟩
  intro x hx
  obtain ⟨s,h⟩ := mem_sdiff.mp hx
  rw [mem_union,mem_union] at h
  have p := eligible s
  refine ⟨p,s,fun i => h (.inl (.inl i)), fun z => h (.inl (.inr z)),?_⟩
  exact Nat.le_of_not_lt fun l => h (.inr (mem_filter.mpr ⟨p,l⟩))

#print axioms high_count
#print axioms future_count
#print axioms retain_half
#print axioms choose_children

end ThreeCubesResearch.FX.Critical
