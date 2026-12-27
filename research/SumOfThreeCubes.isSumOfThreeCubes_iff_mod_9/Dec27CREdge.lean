import Mathlib.Tactic
import Mathlib.Data.Finset.Max

/-! A change of leading direction across the lower Newton polygon
is detected on a single edge, over integer weights. -/

namespace ThreeCubesResearch.CubicReturn

def height (m : ℕ) (f : ℕ → ℤ) (p q : ℤ) (i : ℕ) : ℤ :=
  q * f i + p * ((i : ℤ) - m)

def Lowest (m : ℕ) (s : Finset ℕ) (f : ℕ → ℤ) (p q : ℤ) (i : ℕ) : Prop :=
  ∀ k ∈ s, height m f p q i ≤ height m f p q k

variable {m : ℕ} {s : Finset ℕ} {f : ℕ → ℤ}

private theorem previous (h0 : 0 ∈ s) (j : ℕ) (hj : 0 < j) :
    ∃ i ∈ s, i < j ∧ ∀ k ∈ s, k < j →
      (f i - f j) * ((j:ℤ) - k) ≤ (f k - f j) * ((j:ℤ) - i) := by
  let a := s.filter (· < j)
  have ha : a.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0,hj⟩⟩
  obtain ⟨i,hi,hm⟩ := a.exists_min_image
    (fun k => (((f k - f j : ℤ) : ℚ) / (((j:ℤ) - k : ℤ) : ℚ))) ha
  obtain ⟨si,hij⟩ := Finset.mem_filter.mp hi
  refine ⟨i,si,hij,?_⟩
  intro k sk hkj
  have h := hm k (Finset.mem_filter.mpr ⟨sk,hkj⟩)
  have H := (div_le_div_iff₀
    (Int.cast_pos.mpr (show 0 < (j:ℤ) - i by omega))
    (Int.cast_pos.mpr (show 0 < (j:ℤ) - k by omega))).mp h
  exact_mod_cast H

private theorem continue_right {j k i : ℕ} {a b : ℤ} (hb : 0 < b)
    (hi : i < j) (hk : j < k)
    (vi : height m f a b j ≤ height m f a b i)
    (vk : height m f a b j ≤ height m f a b k) :
    height m f (f i - f j) ((j:ℤ) - i) j ≤
      height m f (f i - f j) ((j:ℤ) - i) k := by
  have h₁ := mul_le_mul_of_nonneg_right vi (show 0 ≤ (k:ℤ) - j by omega)
  have h₂ := mul_le_mul_of_nonneg_right vk (show 0 ≤ (j:ℤ) - i by omega)
  apply le_of_mul_le_mul_left _ hb
  unfold height at *
  linarith only [h₁, h₂]

/-- The color can be an arbitrary predicate on coefficient indices. -/
theorem change (m : ℕ) (f : ℕ → ℤ) (P : ℕ → Prop) (N : ℕ)
    (h0 : 0 ∈ s) (hN : N ∈ s) (hmax : ∀ k ∈ s, k ≤ N)
    (a0 : P 0) (aN : ¬ P N) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ p q : ℤ,
      i < j ∧ P i ∧ ¬ P j ∧ 0 < q ∧
      Lowest m s f p q j ∧ height m f p q i = height m f p q j := by
  classical
  let r := s.filter fun j => ¬ P j ∧
      (j=N ∨ ∃ a b : ℤ, 0 < b ∧ Lowest m s f a b j)
  have hr : r.Nonempty := ⟨N, Finset.mem_filter.mpr ⟨hN,aN,Or.inl rfl⟩⟩
  let j := r.min' hr
  have hj : j ∈ r := r.min'_mem hr
  obtain ⟨sj,nj,bj⟩ := Finset.mem_filter.mp hj
  have jp : 0 < j := Nat.pos_of_ne_zero (fun k => nj (k ▸ a0))
  obtain ⟨i,si,ij,le⟩ := previous (f:=f) h0 j jp
  let p := f i - f j
  let q := (j:ℤ) - i
  have hq : 0 < q := by unfold q;omega
  have tie : height m f p q i = height m f p q j := by
    unfold height p q
    ring
  have low : Lowest m s f p q j := by
    intro k sk
    rcases lt_trichotomy k j with kj|rfl|jk
    · unfold height p q
      linarith only [le k sk kj]
    · exact le_rfl
    · rcases bj with ee|⟨u,v,hv,hl⟩
      · have := hmax k sk
        omega
      exact continue_right hv ij jk (hl i si) (hl k sk)
  refine ⟨i,si,j,sj,p,q,ij,?_,nj,hq,low,tie⟩
  by_contra ni
  have ir : i ∈ r := Finset.mem_filter.mpr ⟨si,ni,Or.inr ⟨p,q,hq,fun k sk => by
    rw [tie]
    exact low k sk⟩⟩
  exact (not_le_of_gt ij) (r.min'_le i ir)

#print axioms change
end ThreeCubesResearch.CubicReturn
