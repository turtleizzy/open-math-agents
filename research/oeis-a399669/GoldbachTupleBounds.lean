import TupleGrowth
import GoldbachTupleCounts

namespace A399669.TupleSieve
open Filter Finset Real Topology

lemma good_quad {E h : ℕ} (hh : 0<h) (hE : 2*h<E) (Y : ℕ) :
    Good (quadOffsets E h) (badModulus E h) Y := by
  refine ⟨⟨h,mem_insert_self ..⟩,?_⟩
  intro p hp
  obtain ⟨hl,hn⟩ := mem_filter.1 hp
  obtain ⟨h4,hi⟩ := offsets_separate hh hE (Nat.mem_primesLE.1 hl).2 hn
  exact ⟨(offsets_cards hh hE).2 ▸ h4,hi⟩

lemma good_triple {E h : ℕ} (hh : 0<h) (hE : 2*h<E) (Y : ℕ) :
    Good (tripleOffsets E h) (badModulus E h) Y := by
  refine ⟨⟨0,mem_insert_self ..⟩,?_⟩
  intro p hp
  have hg := (good_quad hh hE Y).2 p hp
  have h4 := (offsets_cards hh hE).2
  rw [h4] at hg
  exact ⟨by rw [(offsets_cards hh hE).1];omega,hg.2.mono (Finset.subset_insert _ _)⟩

def evenSum (n : ℕ) := 2*n+2

theorem evenSum_tendsto : Tendsto evenSum atTop atTop :=
  tendsto_atTop_mono (fun n => by change n≤2*n+2;omega) tendsto_id

/-- Uniform over every individual even sum E=2n+2 and every 4H<E. -/
theorem source_triple_loss :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 4*H<evenSum n →
      (removedSummands H n:ℝ) ≤ H*(C*(1+log (log (evenSum n)))^4*(evenSum n)/(log (evenSum n))^3) := by
  obtain ⟨C,hC,h⟩ := tuple_polyloglog 3 8 (Or.inl rfl)
  refine ⟨C,hC,?_⟩
  filter_upwards [evenSum_tendsto.eventually h,eventually_ge_atTop (2:ℕ)] with n hu hn H hH
  let E := evenSum n
  have h6 : 6≤E := by dsimp [E,evenSum];omega
  change 4*H<E at hH
  have hsum := removed_le_triples H n (by omega)
  change (removedSummands H n:ℝ) ≤ H*(C*(1+log (log E))^4*E/(log E)^3)
  calc
    _ ≤ ∑j∈Icc 1 H,((primeTuples (tripleOffsets E (2*j)) E).card:ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _j∈Icc 1 H,(C*(1+log (log E))^4*E/(log E)^3) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_Icc.1 hj
      have hh : 0<2*j := by omega
      have he : 2*(2*j)<E := by omega
      exact hu _ _ (offsets_cards hh he).1 (modulus_pos hh he) (modulus_bound h6 (by omega)) (good_triple hh he)
    _ = _ := by simp

/-- At every sufficiently large even sum, the ordinary ordered count is at
most twice the literal source count plus a uniform four-prime sieve error. -/
theorem source_quadruple_bound :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      ((ordinarySummands n).card:ℝ) ≤ 2*((counts n).card:ℝ)+
        C*(1+log (log (evenSum n)))^4*(evenSum n)/(log (evenSum n))^4 := by
  obtain ⟨C,hC,h⟩ := tuple_polyloglog 4 8 (Or.inr rfl)
  refine ⟨C,hC,?_⟩
  filter_upwards [evenSum_tendsto.eventually h,eventually_ge_atTop (2:ℕ)] with n hu hn
  let E := evenSum n
  have h6 : 6≤E := by dsimp [E,evenSum];omega
  have hh : 0<(2:ℕ) := by decide
  have he : 2*2<E := by omega
  have hs := ordinary_le_new_and_quadruples n (by omega)
  rw [newAcross_one] at hs
  calc
    _ ≤ 2*((counts n).card:ℝ)+((primeTuples (quadOffsets E 2) E).card:ℝ) := by exact_mod_cast hs
    _ ≤ _ := by
      have := hu _ _ (offsets_cards hh he).2 (modulus_pos hh he) (modulus_bound h6 (by omega)) (good_quad hh he)
      gcongr

/-- An ordinary Goldbach representation count above the explicit-order sieve
threshold forces a witness in the exact A399669 statement at that same index. -/
theorem source_witness_from_ordinary :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      C*(1+log (log (evenSum n)))^4*(evenSum n)/(log (evenSum n))^4 < ((ordinarySummands n).card:ℝ) →
      ∃ p : ℕ, p.Prime ∧ p<2*n ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime := by
  obtain ⟨C,hC,h⟩ := source_quadruple_bound
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn hcount
  have hp : 0<((counts n).card:ℝ) := by linarith
  obtain ⟨p,hp⟩ := card_pos.1 (by exact_mod_cast hp : 0<(counts n).card)
  obtain ⟨hr,pp,hnp,hp'⟩ := mem_filter.1 hp
  exact ⟨p,pp,mem_range.1 hr,hnp,hp'⟩

end A399669.TupleSieve
#print axioms A399669.TupleSieve.source_triple_loss
#print axioms A399669.TupleSieve.source_quadruple_bound
#print axioms A399669.TupleSieve.source_witness_from_ordinary
