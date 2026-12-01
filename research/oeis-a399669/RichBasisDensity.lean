import PositiveProportion

namespace A399669.AdditiveBasis
open Finset Filter Real Topology
open scoped Classical

/-- Indices with more than A n/log²n summands surviving L previous partitions. -/
def richIndices (L : ℕ) (A : ℝ) : Set ℕ :=
  {n | L<n ∧ A*n/(log n)^2 < ((newAcross L n).card:ℝ)}

/-- For each fixed progression, these indices occupy a positive lower density
even when the threshold is measured at each index's own scale. -/
theorem rich_indices_density (L m a : ℕ) (hm : 0 < m) (A : ℝ) (hA : 0≤A) :
    ∃ d : ℝ, 0<d ∧ ∀ᶠ X : ℕ in atTop, d*X ≤
      (((Ioc 0 X).filter (fun n => n∈richIndices L A ∧ n ≡ a [MOD m])).card:ℝ) := by
  obtain ⟨d,hd,hf⟩ := positive_proportion L m a hm (4*A) (by positivity)
  let δ := d/2
  have hδ : 0<δ := by dsimp [δ];positivity
  have hlim := (tendsto_const_nhds (x:=δ^2)).pos_mul_atTop (by positivity : 0<δ^2) (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hf,hlim.eventually_ge_atTop 2,eventually_ge_atTop (2:ℕ)] with X hX hbig hX2
  let E := Ioc 0 ⌊δ*X⌋₊
  let G := (Ioc 0 X).filter fun n => n∈richIndices L A ∧ n ≡ a [MOD m]
  have hx : 1<(X:ℝ) := by exact_mod_cast (show 1<X by omega)
  change 2≤δ^2*(X:ℝ) at hbig
  have hsub : richAbove L m a X (4*A*X/(log X)^2) ⊆ E∪G := by
    intro n hn
    obtain ⟨hi,hL,ha,ht⟩ := mem_filter.1 hn
    have hnX : n≤X := Nat.lt_succ_iff.1 (mem_range.1 hi)
    by_cases hn0 : n≤⌊δ*X⌋₊
    · exact mem_union_left _ (mem_Ioc.2 ⟨by omega,hn0⟩)
    have hlarge : δ*X ≤ (n:ℝ) := le_of_not_ge (fun hh => hn0 (Nat.le_floor hh))
    have hsq : (X:ℝ) ≤ (n:ℝ)^2 := by
      have hm := mul_le_mul_of_nonneg_right hbig (Nat.cast_nonneg (α:=ℝ) X)
      have hh := pow_le_pow_left₀ (mul_nonneg hδ.le (by positivity)) hlarge 2
      nlinarith
    have hn1 : 1<n := by
      by_contra! h
      have h' : (n:ℝ)≤1 := by exact_mod_cast h
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.2 h')]
    have hln := log_pos (by exact_mod_cast hn1 : 1<(n:ℝ))
    have hlog : log (X:ℝ) ≤ 2*log n := by simpa [log_pow] using log_le_log (by linarith : 0<(X:ℝ)) hsq
    refine mem_union_right _ (mem_filter.2 ⟨mem_Ioc.2 ⟨by omega,hnX⟩,⟨hL,lt_of_le_of_lt ?_ ht⟩,ha⟩)
    rw [div_le_div_iff₀ (by positivity) (by positivity [log_pos hx])]
    have hpower := pow_le_pow_left₀ (log_pos hx).le hlog 2
    have hle := mul_le_mul_of_nonneg_left hpower (mul_nonneg hA (Nat.cast_nonneg (α:=ℝ) n))
    have hx' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show (n:ℝ)≤X by exact_mod_cast hnX) hA)
      (sq_nonneg (log (n:ℝ)))
    nlinarith
  have hcard : ((richAbove L m a X (4*A*X/(log X)^2)).card:ℝ) ≤ (E.card:ℝ)+G.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le E G)
  have hE : (E.card:ℝ)≤δ*X := by simpa [E] using Nat.floor_le (show 0≤δ*(X:ℝ) by positivity)
  change δ*X≤G.card
  dsimp [δ] at hE ⊢
  linarith

end A399669.AdditiveBasis
#print axioms A399669.AdditiveBasis.rich_indices_density
