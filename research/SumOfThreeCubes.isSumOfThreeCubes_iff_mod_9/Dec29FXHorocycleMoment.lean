import Dec29FXLittleTree

/-! The moment bound for a finite list of bounded tests, given a
uniform bound on the joint averages with a singleton direction. -/
namespace ThreeCubesResearch.FX.Horocycle

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {k : ℕ}

theorem singleton (w : Fin (2*k) → α) (hw : k < (univ.image w).card) :
    ∃ a, (univ.filter fun i => w i = a).card = 1 := by
  by_contra! h
  have hle : ∑ _a ∈ univ.image w, 2 ≤
      ∑ a ∈ univ.image w, (univ.filter fun i => w i = a).card := by
    refine sum_le_sum fun a ha => ?_
    obtain ⟨i,hi,he⟩ := mem_image.mp ha
    have hp : 0 < (univ.filter fun i => w i = a).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
    have hn := h a
    omega
  have ht : Set.MapsTo w ↑(univ : Finset (Fin (2*k))) ↑(univ.image w) :=
    fun i hi => mem_image.mpr ⟨i,hi,rfl⟩
  rw [←card_eq_sum_card_fiberwise ht] at hle
  simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hle
  omega

theorem few_patterns (hk : 0 < k) :
    (univ.filter fun w : Fin (2*k) → α => (univ.image w).card ≤ k).card ≤
    Fintype.card α ^ k * k^(2*k) := by
  let S := univ.filter fun w : Fin (2*k) → α => (univ.image w).card ≤ k
  let P := (Fin k → α) × (Fin (2*k) → Fin k)
  let f : P → (Fin (2*k) → α) := fun p i => p.1 (p.2 i)
  have hs : Set.SurjOn f ↑(univ : Finset P) ↑S := by
    intro w hw
    let T := univ.image w
    have ht : Fintype.card T ≤ k := (Fintype.card_coe T).le.trans (mem_filter.mp hw).2
    let r : Fin (2*k) → T := fun i => ⟨w i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    let g : T → Fin k := Fin.castLE ht ∘ Fintype.equivFin T
    have hg : Function.Injective g :=
      (Fin.castLE_injective ht).comp (Fintype.equivFin T).injective
    let _ : Nonempty T := ⟨r ⟨0,by omega⟩⟩
    let g' := Function.invFun g
    have hg' : Function.LeftInverse g' g := Function.leftInverse_invFun hg
    refine ⟨(fun i => (g' i).val, g ∘ r),mem_univ _,?_⟩
    funext i
    change (g' (g (r i))).val = _
    rw [hg' (r i)]
  have hl := card_le_card_of_surjOn f hs
  simpa only [P,S,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using hl

theorem even_moment {Ω : Type*} (L : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (f : α → Ω → ℝ) (hk : 0 < k) {e : ℝ} (he : 0 ≤ e)
    (h1 : ∀ w : Fin (2*k) → α, L (fun x => ∏ i, f (w i) x) ≤ 1)
    (hs : ∀ w : Fin (2*k) → α, (∃ a, (univ.filter fun i => w i = a).card = 1) →
      L (fun x => ∏ i, f (w i) x) ≤ e) :
    L (fun x => (∑ i, f i x) ^ (2*k)) ≤
      (Fintype.card α : ℝ)^k * (k:ℝ)^(2*k) + (Fintype.card α : ℝ)^(2*k)*e := by
  let t : (Fin (2*k) → α) → Ω → ℝ := fun w x => ∏ i, f (w i) x
  have hsum : (fun x => (∑ i, f i x) ^ (2*k)) = ∑ w, t w := by
    funext x
    rw [Finset.sum_apply,Fintype.sum_pow]
  rw [hsum,map_sum]
  calc
    _ ≤ ∑ w : Fin (2*k) → α, ((if (univ.image w).card ≤ k then (1:ℝ) else 0)+e) := by
      apply sum_le_sum
      intro w _
      by_cases h : (univ.image w).card ≤ k
      · rw [if_pos h]
        exact (h1 w).trans (le_add_of_nonneg_right he)
      · rw [if_neg h,zero_add]
        exact hs w (singleton w (Nat.lt_of_not_le h))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_boole,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_pow]
      exact add_le_add_left (by exact_mod_cast (few_patterns (α:=α) hk)) _

#print axioms singleton
#print axioms few_patterns
#print axioms even_moment

end ThreeCubesResearch.FX.Horocycle
