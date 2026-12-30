import Dec29ICNLineWeight
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Floor.Semiring

/-! Counting Taylor coefficients by reflection in a weighted rectangle. -/

namespace ThreeCubesResearch.ICN.Line

open Finset

theorem reflect_count (S : Finset (ℕ × ℕ)) {t w : ℝ} (ht : 0 < t)
    (hw : 0 ≤ w) (hs : ∀ p ∈ S, (p.1:ℝ) + t*p.2 ≤ w) :
    2*t*S.card ≤ (w+1+t)^2 := by
  let m := ⌊w⌋₊+1
  let n := ⌊w/t⌋₊+1
  have hm : w < (m:ℝ) := by simpa [m] using Nat.lt_floor_add_one w
  have hn : w < t*n := by
    rw [mul_comm, ← div_lt_iff₀ ht]
    simpa [n] using Nat.lt_floor_add_one (w/t)
  have bounds (p : ℕ × ℕ) (hp : p ∈ S) : p.1 ≤ m ∧ p.2 ≤ n := by
    have hx : (p.1:ℝ) ≤ w := by
      linarith [hs p hp, mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) p.2)]
    have hy : (p.2:ℝ) ≤ w/t := by
      rw [le_div_iff₀ ht]
      linarith [hs p hp,Nat.cast_nonneg (α:=ℝ) p.1]
    exact ⟨Nat.le.step (Nat.le_floor hx), Nat.le.step (Nat.le_floor hy)⟩
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (m-p.1,n-p.2)
  have inj : Set.InjOn f ↑S := by
    intro p hp q hq e
    obtain ⟨h₁,h₂⟩ := bounds p hp
    obtain ⟨h₃,h₄⟩ := bounds q hq
    simp only [f,Prod.mk.injEq] at e
    apply Prod.ext <;> omega
  have hd : Disjoint S (S.image f) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx'
    obtain ⟨h₁,h₂⟩ := bounds p hp
    have he := hs (f p) hx
    simp only [f,Nat.cast_sub h₁,Nat.cast_sub h₂] at he
    nlinarith [hs p hp]
  have hsub : S ∪ S.image f ⊆ range (m+1) ×ˢ range (n+1) := by
    intro p hp
    rw [mem_product,mem_range,mem_range]
    rcases mem_union.mp hp with h | h
    · obtain ⟨h₁,h₂⟩ := bounds p h
      omega
    · obtain ⟨q,_,rfl⟩ := mem_image.mp h
      simp only [f]
      omega
  have he := card_le_card hsub
  rw [card_union_of_disjoint hd,card_image_of_injOn inj,card_product,card_range,card_range] at he
  have he' : (S.card:ℝ) + S.card ≤ ((m:ℝ)+1)*(n+1:ℝ) := by exact_mod_cast he
  have hu : (m:ℝ)+1 ≤ w+2 := by
    simp only [m,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le hw]
  have hv : t*((n:ℝ)+1) ≤ w+2*t := by
    have h := Nat.floor_le (div_nonneg hw ht.le)
    rw [le_div_iff₀ ht] at h
    simp only [n,Nat.cast_add,Nat.cast_one]
    nlinarith
  calc
    _ ≤ ((m:ℝ)+1)*(t*(n+1:ℝ)) := by nlinarith [mul_le_mul_of_nonneg_left he' ht.le]
    _ ≤ (w+2)*(w+2*t) := mul_le_mul hu hv (by positivity) (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg (t-1)]

theorem order_margin {t : ℝ} (hl : 1 ≤ 3*t) (hu : t ≤ 3)
    (w : ℕ → ℝ) (hw : ∀ k ∈ range 4106, 0 ≤ w k)
    (hs : ∀ k ∈ range 4106, ∃ S : Finset (ℕ × ℕ), S.card = k+1 ∧
        ∀ p ∈ S, (p.1:ℝ)+t*p.2 ≤ w k) :
    4106*25*(1+t) < ∑ k ∈ range 4106, w k := by
  refine weight hl hu w hw ?_
  intro k hk
  obtain ⟨S,he,hS⟩ := hs k hk
  have h := reflect_count S (by linarith : 0 < t) (hw k hk) hS
  rw [he] at h
  simpa using h

#print axioms reflect_count
#print axioms order_margin

end ThreeCubesResearch.ICN.Line
