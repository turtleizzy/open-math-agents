import SquarefreeCubicGrid
import SquarefreeCubicLocalRoots
import SquarefreeSliceDensity

/-! # Small- and large-prime bounds for binary cubic values on a lattice class -/

namespace ThreeCubesResearch.SquarefreeCubicSieveBounds

open Finset SquarefreeCubicGrid SquarefreeCubicSpacing PrimeDenominatorForms

def badAt (a b c d : ℤ) (M A B Y p : ℕ) : Finset (ℕ × ℕ) :=
  (grid Y).filter fun ij =>
    let uv := point M A B Y ij
    (p ∣ uv.1 ∧ p ∣ uv.2) ∨
      (uv.1.Coprime uv.2 ∧ (p : ℤ) ^ 2 ∣ form a b c d uv.1 uv.2)

def Slopes (a b c d : ℤ) (p : ℕ) (S : Finset (ZMod (p ^ 2))) : Prop :=
  ∀ u v : ℕ, u.Coprime v → (p : ℤ) ^ 2 ∣ form a b c d u v →
    ∃ r ∈ S, (u : ZMod (p ^ 2)) = r * v

theorem mem_badAt {a b c d : ℤ} {M A B Y p : ℕ} {ij : ℕ × ℕ} :
    ij ∈ badAt a b c d M A B Y p ↔ ij ∈ grid Y ∧
      ((p ∣ coord M A Y ij.1 ∧ p ∣ coord M B Y ij.2) ∨
        ((coord M A Y ij.1).Coprime (coord M B Y ij.2) ∧
          (p : ℤ) ^ 2 ∣ form a b c d (coord M A Y ij.1) (coord M B Y ij.2))) :=
  mem_filter

theorem small {a b c d : ℤ} {M A B Y p : ℕ} (hp : p.Prime)
    (hd : p ^ 2 ∣ Y) (hm : ¬p ∣ M)
    {S : Finset (ZMod (p ^ 2))} (hs : S.card ≤ 3) (roots : Slopes a b c d p S) :
    (badAt a b c d M A B Y p).card ≤ 4 * (Y ^ 2 / p ^ 2) := by
  classical
  let common := (grid Y).filter fun ij => p ∣ coord M A Y ij.1 ∧ p ∣ coord M B Y ij.2
  let fiber (r : ZMod (p ^ 2)) := (grid Y).filter fun ij =>
    (coord M A Y ij.1 : ZMod (p ^ 2)) = r * (coord M B Y ij.2 : ZMod (p ^ 2))
  have sub : badAt a b c d M A B Y p ⊆ common ∪ S.biUnion fiber := by
    intro ij hij
    obtain ⟨hij, co | ⟨cop, dv⟩⟩ := mem_filter.mp hij
    · exact mem_union_left _ (mem_filter.mpr ⟨hij, co⟩)
    · obtain ⟨r, hr, e⟩ := roots _ _ cop dv
      exact mem_union_right _ (mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨hij, e⟩⟩)
  have cop := (hp.coprime_iff_not_dvd.mpr hm).symm
  have cm := count_common_small M A B Y p hp.pos ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd)
    ((ZMod.isUnit_iff_coprime ..).mpr cop)
  have cc := Finset.card_biUnion_le_card_mul S fiber (Y ^ 2 / p ^ 2) fun r _ =>
    count_root_small M A B Y (p ^ 2) (pow_pos hp.pos _) hd
      ((ZMod.isUnit_iff_coprime ..).mpr (cop.pow_right 2)) r
  exact (card_le_card sub).trans <| (card_union_le _ _).trans <| calc
    _ ≤ Y ^ 2 / p ^ 2 + 3 * (Y ^ 2 / p ^ 2) :=
      Nat.add_le_add cm (cc.trans (Nat.mul_le_mul_right _ hs))
    _ = _ := by omega

theorem large {a b c d : ℤ} {M A B Y p : ℕ} (hp : p.Prime)
    (ha : A < M) (hb : B < M) (hy : 0 < Y)
    {S : Finset (ZMod (p ^ 2))} (hs : S.card ≤ 3) (roots : Slopes a b c d p S) :
    (badAt a b c d M A B Y p).card ≤ 3 + 4 * (8 * (M * Y) ^ 2 / p ^ 2) := by
  classical
  let X := M * Y
  have hm := Nat.zero_lt_of_lt ha
  have hx : 0 < X := Nat.mul_pos hm hy
  let common := (box X).filter fun ij => p ∣ ij.1 ∧ p ∣ ij.2
  let fiber (r : ZMod (p ^ 2)) := (box X).filter fun ij =>
    ij.1.Coprime ij.2 ∧ (ij.1 : ZMod (p ^ 2)) = r * (ij.2 : ZMod (p ^ 2))
  have ct : (badAt a b c d M A B Y p).card ≤ (common ∪ S.biUnion fiber).card := by
    apply card_le_card_of_injOn (point M A B Y) _ (point_injective hm A B Y).injOn
    intro ij hij
    obtain ⟨hij, co | ⟨cop, dv⟩⟩ := mem_filter.mp hij
    · exact mem_union_left _ (mem_filter.mpr ⟨point_mem_box ha hb hij, co⟩)
    · obtain ⟨r, hr, e⟩ := roots _ _ cop dv
      exact mem_union_right _ (mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨point_mem_box ha hb hij, cop, e⟩⟩)
  have cm : common.card ≤ 8 * X ^ 2 / p ^ 2 :=
    (count_common_large X p hx hp.pos).trans (Nat.div_le_div_right (by omega))
  have cc := Finset.card_biUnion_le_card_mul S fiber (8 * X ^ 2 / p ^ 2 + 1) fun r _ =>
    count_class X (p ^ 2) hx (pow_pos hp.pos _) r
  exact ct.trans <| (card_union_le _ _).trans <| calc
    _ ≤ 8 * X ^ 2 / p ^ 2 + 3 * (8 * X ^ 2 / p ^ 2 + 1) :=
      Nat.add_le_add cm (cc.trans (Nat.mul_le_mul_right _ hs))
    _ = _ := by dsimp [X]; omega

/-- Summing integer floors gives an error independent of the upper limit. -/
theorem sum_inv_sq (C K P : ℕ) (hK : 0 < K) :
    ∑ k ∈ Ico K P, C / (k + 1) ^ 2 ≤ C / K := by
  by_cases h : K ≤ P
  · have e := SquarefreeSliceDensity.tail C K (P - K) hK
    rw [Nat.add_sub_of_le h] at e
    exact (Nat.le_add_right _ _).trans e
  · simp [Ico_eq_empty_of_le (by omega : P ≤ K)]

/-- A finite sieve on the parameter grid, with separate estimates on either side
of `W`. Indices in the sums are shifted by one to use the telescoping bound. -/
theorem uncovered {Y K W P V m e : ℕ} (hK : 0 < K) (hW : 0 < W)
    (events : ℕ → Finset (ℕ × ℕ))
    (low : ∀ k ∈ Ico K W, (events (k + 1)).card ≤ m * (Y ^ 2 / (k + 1) ^ 2))
    (high : ∀ k ∈ Ico W P, (events (k + 1)).card ≤ e + m * (V / (k + 1) ^ 2))
    (margin : m * (Y ^ 2 / K) + (e * P + m * (V / W)) < Y ^ 2) :
    ∃ ij ∈ grid Y, ∀ p : ℕ, K < p → p ≤ P → ij ∉ events p := by
  classical
  let lo := (Ico K W).biUnion fun k => events (k + 1)
  let hi := (Ico W P).biUnion fun k => events (k + 1)
  have lc : lo.card ≤ m * (Y ^ 2 / K) := calc
    _ ≤ ∑ k ∈ Ico K W, (events (k + 1)).card := card_biUnion_le
    _ ≤ ∑ k ∈ Ico K W, m * (Y ^ 2 / (k + 1) ^ 2) := sum_le_sum low
    _ = m * (∑ k ∈ Ico K W, Y ^ 2 / (k + 1) ^ 2) := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_inv_sq _ _ _ hK)
  have hc : hi.card ≤ e * P + m * (V / W) := calc
    _ ≤ ∑ k ∈ Ico W P, (events (k + 1)).card := card_biUnion_le
    _ ≤ ∑ k ∈ Ico W P, (e + m * (V / (k + 1) ^ 2)) := sum_le_sum high
    _ = e * (P - W) + m * (∑ k ∈ Ico W P, V / (k + 1) ^ 2) := by
      rw [sum_add_distrib, ← mul_sum]
      simp [mul_comm]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left e (Nat.sub_le _ _))
      (Nat.mul_le_mul_left _ (sum_inv_sq _ _ _ hW))
  have ct := (card_union_le lo hi).trans (Nat.add_le_add lc hc)
  have nsub : ¬grid Y ⊆ lo ∪ hi := by
    intro s
    have le := card_le_card s
    rw [grid,card_product,card_range,pow_two] at *
    omega
  obtain ⟨ij, hg, hn⟩ := Finset.not_subset.mp nsub
  refine ⟨ij, hg, fun p hp hpP mem => hn ?_⟩
  have pred : p - 1 + 1 = p := by omega
  by_cases hl : p ≤ W
  · exact mem_union_left _ (mem_biUnion.mpr ⟨p - 1, mem_Ico.mpr ⟨by omega, by omega⟩, pred.symm ▸ mem⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨p - 1, mem_Ico.mpr ⟨by omega, by omega⟩, pred.symm ▸ mem⟩)

#print axioms small
#print axioms large
#print axioms sum_inv_sq
#print axioms uncovered

end ThreeCubesResearch.SquarefreeCubicSieveBounds
