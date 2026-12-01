import RichProgressionBasis
import GapTypicalHistory

namespace A399669.AdditiveBasis
open Finset Filter Real Topology
open scoped Classical
noncomputable section

/-- Rich indices with their own prescribed histories. -/
def growingRichIndices (H : ℕ → ℕ) (A : ℝ) : Set ℕ :=
  {n | 1<n ∧ A*n/(log n)^2 < ((newAcross (H n) n).card:ℝ)}

/-- Deleting the density-zero deficit exceptions preserves positive lower
density inside every fixed progression even for a non-monotone sublog history. -/
theorem growingRich_dense (H : ℕ → ℕ)
    (hH : Tendsto (fun n : ℕ => (H n:ℝ)/log n) atTop (𝓝 0)) (A : ℝ) (hA : 0≤A) :
    DenseInClasses (growingRichIndices H A) := by
  intro m a hm
  obtain ⟨c,hc,hbase⟩ := rich_indices_density 1 m a hm (A+1) (by linarith)
  have hd := pointwise_history_loss m a hm H hH 1 (by norm_num)
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [hbase,hd.eventually (gt_mem_nhds (by positivity : 0<c/2)),eventually_gt_atTop (0:ℕ)] with X hcX hsmall hX
  let S := (Ioc 0 X).filter (fun n => n∈richIndices 1 (A+1) ∧ n ≡ a [MOD m])
  let T := (Ioc 0 X).filter (fun n => n∈growingRichIndices H A ∧ n ≡ a [MOD m])
  let E := lossExceptions m a X H (fun n => (1:ℝ)*n/(log n)^2)
  have hsub : S ⊆ T ∪ E := by
    intro n hn
    obtain ⟨hi,hr,ha⟩ := mem_filter.1 hn
    obtain ⟨hn1,hh⟩ := hr
    by_cases he : (1:ℝ)*n/(log n)^2 ≤ (removedSummands (H n) n:ℝ)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_filter.2
        ⟨mem_range.2 (Nat.lt_succ_of_le (mem_Ioc.1 hi).2),hn1,ha⟩,he⟩)
    refine mem_union_left _ (mem_filter.2 ⟨hi,⟨hn1,?_⟩,ha⟩)
    have hs (L : ℕ) : (newAcross L n).card ≤ (ordinarySummands n).card := by
      rw [←newAcross_zero_eq_ordinary n hn1];exact card_le_card (newAcross_antitone n (Nat.zero_le _))
    change ¬(1:ℝ)*n/(log n)^2 ≤ (((ordinarySummands n).card-(newAcross (H n) n).card:ℕ):ℝ) at he
    rw [Nat.cast_sub (hs _)] at he
    change (A+1)*n/(log n)^2 < ((newAcross 1 n).card:ℝ) at hh
    rw [add_mul,add_div] at hh
    linarith [show ((newAcross 1 n).card:ℝ)≤(ordinarySummands n).card by exact_mod_cast hs 1]
  have hcard : (S.card:ℝ) ≤ (T.card:ℝ)+E.card := by exact_mod_cast (card_le_card hsub).trans (card_union_le T E)
  change c*X≤S.card at hcX
  change (E.card:ℝ)/X<c/2 at hsmall
  change c/2*X≤T.card
  have hh := (div_lt_iff₀ (by exact_mod_cast hX : (0:ℝ)<X)).1 hsmall
  linarith

/-- Full progression classification with arbitrary sublogarithmic histories
that can vary from one summand of the representation to the next. -/
theorem growing_rich_progression_basis (H : ℕ → ℕ)
    (hH : Tendsto (fun n : ℕ => (H n:ℝ)/log n) atTop (𝓝 0))
    (m a B : ℕ) (hm : 0 < m) (A : ℝ) (hA : 0≤A) :
    ∃ h M : ℕ, ∀ n : ℕ, M≤n →
      (a.gcd m ∣ n ↔ ∃ l : List ℕ, l.length≤h ∧
        (∀ j∈l,B<j ∧ j ≡ a [MOD m] ∧ 1<j ∧ A*j/(log j)^2 < ((newAcross (H j) j).card:ℝ)) ∧ l.sum=n) :=
  progression_basis_of_density _ (growingRich_dense H hH A hA) m a B hm

end
end A399669.AdditiveBasis
#print axioms A399669.AdditiveBasis.growingRich_dense
#print axioms A399669.AdditiveBasis.growing_rich_progression_basis
