import SquarefreeCubicRectangles
import Mathlib.NumberTheory.Chebyshev

/-! The error of one point per root in a rectangular squarefree sieve is
summed only over primes. Chebyshev's bound absorbs that error when the long
side is of the order of the square of the short side. -/
namespace ThreeCubesResearch.RectangularPrimeSieve

open Finset Filter SquarefreeCubicGrid
open scoped Topology

private theorem count_primes (L P : ℕ) :
    ((Ico L P).filter fun k => (k+1).Prime).card ≤ P.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply card_le_card_of_injOn (fun k : ℕ => k+1)
  · intro k hk
    obtain ⟨hk,hp⟩ := mem_filter.mp hk
    exact Nat.mem_primesLE.mpr ⟨(mem_Ico.mp hk).2,hp⟩
  · exact (fun _ _ _ _ h => Nat.add_right_cancel h)

theorem select {U V K W P C m e : ℕ} (kp : 0<K) (wp : 0<W)
    (event : ℕ → Finset (ℕ×ℕ))
    (low : ∀ k ∈ Ico K W,(event (k+1)).card ≤ m*(U*V/(k+1)^2))
    (high : ∀ k ∈ Ico W P,(event (k+1)).card ≤ (if (k+1).Prime then e else 0)+m*(C/(k+1)^2))
    (margin : m*(U*V/K)+(e*P.primeCounting+m*(C/W))<U*V) :
    ∃ z ∈rectGrid U V, ∀ p, K<p → p≤P → z∉event p := by
  classical
  let lo := (Ico K W).biUnion fun k => event (k+1)
  let hi := (Ico W P).biUnion fun k => event (k+1)
  have lowbound : lo.card ≤ m*(U*V/K) := calc
    _ ≤ ∑ k ∈ Ico K W,(event (k+1)).card := card_biUnion_le
    _ ≤ ∑ k ∈ Ico K W,m*(U*V/(k+1)^2) := sum_le_sum low
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (SquarefreeCubicSieveBounds.sum_inv_sq _ _ _ kp)
  have primepart : (∑ k ∈ Ico W P, if (k+1).Prime then e else 0) ≤ e*P.primeCounting := by
    rw [← sum_filter]
    simpa [mul_comm] using Nat.mul_le_mul_left e (count_primes W P)
  have highbound : hi.card ≤ e*P.primeCounting+m*(C/W) := calc
    _ ≤ ∑ k ∈ Ico W P,(event (k+1)).card := card_biUnion_le
    _ ≤ ∑ k ∈ Ico W P,((if (k+1).Prime then e else 0)+m*(C/(k+1)^2)) := sum_le_sum high
    _ = _ := by rw [sum_add_distrib,←mul_sum]
    _ ≤ _ := Nat.add_le_add primepart (Nat.mul_le_mul_left _ (SquarefreeCubicSieveBounds.sum_inv_sq _ _ _ wp))
  have gap : ¬rectGrid U V ⊆ lo ∪ hi := by
    intro sub
    have smaller := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add lowbound highbound))
    rw [rectGrid,card_product,card_range,card_range] at smaller
    omega
  obtain ⟨z,hz,ne⟩ := not_subset.mp gap
  refine ⟨z,hz,fun p pk pp h => ne ?_⟩
  have eqn : p-1+1=p := by omega
  by_cases pw : p≤W
  · exact mem_union_left _ (mem_biUnion.mpr ⟨p-1,mem_Ico.mpr ⟨by omega,by omega⟩,eqn.symm ▸ h⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨p-1,mem_Ico.mpr ⟨by omega,by omega⟩,eqn.symm ▸ h⟩)

theorem sparse_count (e : ℕ) : ∀ᶠ N : ℕ in atTop, e*N.primeCounting≤N := by
  have pi := (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num)).filter_mono
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have logbig := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((e:ℝ)*(Real.log 4+1)+1)
  filter_upwards [pi,logbig,eventually_ge_atTop 2] with N hn hl nn
  change (⌊(N:ℝ)⌋₊.primeCounting:ℝ)≤(Real.log 4+1)*N/Real.log N at hn
  change (e:ℝ)*(Real.log 4+1)+1≤Real.log N at hl
  rw [Nat.floor_natCast] at hn
  have lp : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have est := mul_le_mul_of_nonneg_left ((le_div_iff₀ lp).mp hn) (show 0≤(e:ℝ) by positivity)
  have large : (e:ℝ)*(Real.log 4+1)≤Real.log (N:ℝ) := by linarith
  have le := mul_le_mul_of_nonneg_right large (show 0≤(N:ℝ) by positivity)
  exact_mod_cast (le_of_mul_le_mul_right (by nlinarith only [est,le] :
    ((e:ℝ)*N.primeCounting)*Real.log (N:ℝ)≤(N:ℝ)*Real.log (N:ℝ)) lp)

#print axioms select
#print axioms sparse_count
end ThreeCubesResearch.RectangularPrimeSieve
