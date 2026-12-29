import Dec29SevenResonance

/-! Bounds for a finite set with separated integer slices and uniformly bounded fibers. -/
namespace ThreeCubesResearch.Seven

open Finset

variable {R d K W : ℤ}

theorem separated_card (S : Finset ℤ) (pd : 0< d) (ud : d≤2*R)
    (b : ∀ x∈S, |x|≤ R) (h : ∀ x∈S, ∀ y∈S, x≠y → d≤ |x-y|) :
    (S.card:ℤ)*d≤4*R := by
  let f (x : ℤ) := (x+R)/d
  have up : 0≤(2*R)/d := Int.ediv_nonneg (by omega) pd.le
  have u : S.card ≤ (Icc (0:ℤ) (2*R/d)).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      have g := abs_le.mp (b x hx)
      exact mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) pd.le,Int.ediv_le_ediv pd (by omega)⟩
    · intro x hx y hy e
      by_contra ne
      have k := h x hx y hy ne
      have l (t : ℤ) : f t*d≤ t+R := Int.ediv_mul_le _ pd.ne'
      have m (t : ℤ) : t+R< (f t+1)*d := Int.lt_ediv_add_one_mul_self _ pd
      have x1 := l x
      have x2 := m x
      rw [e] at x1 x2
      exact k.not_gt (abs_lt.mpr ⟨by linarith [m y],by linarith [l y]⟩)
  rw [Int.card_Icc] at u
  have v : (S.card:ℤ)≤2*R/d+1 := by omega
  linarith [mul_le_mul_of_nonneg_right v pd.le, Int.ediv_mul_le (2*R) pd.ne']

theorem slices {α : Type*} (S : Finset α) (f : α → ℤ)
    (pd : 0< d) (ud : d≤2*R) (pk : 0≤ K)
    (b : ∀ x∈S, |f x|≤ R) (h : ∀ x∈S, ∀ y∈S, f x≠f y → d≤ |f x-f y|)
    (c : ∀ U : Finset α, U⊆S → (∀ x∈U, ∀ y∈U, f x=f y) → (U.card:ℤ)*W≤ K) :
    (S.card:ℤ)*W*d≤4*R*K := by
  have i : ((S.image f).card:ℤ)*d≤4*R := by
    apply separated_card _ pd ud
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact b a ha
    · intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact h a ha b hb
  have j : (S.card:ℤ)*W≤((S.image f).card:ℤ)*K := by
    rw [card_eq_sum_card_image f S,Nat.cast_sum,sum_mul]
    calc
      _ ≤ ∑ _ ∈ S.image f, K := by
        refine sum_le_sum fun t _ => c _ (filter_subset _ _) ?_
        intro x hx y hy
        exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      _ = _ := by simp
  linarith [mul_le_mul_of_nonneg_right j pd.le,mul_le_mul_of_nonneg_right i pk]

#print axioms separated_card
#print axioms slices

end ThreeCubesResearch.Seven
