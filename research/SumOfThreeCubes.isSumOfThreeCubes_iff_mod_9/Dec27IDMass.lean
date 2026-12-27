import Dec27IDRoot

/-! The contribution saved at primes two modulo three tends to infinity
per input. Only Dirichlet divergence and a Chebyshev upper bound are used. -/

noncomputable section
namespace ThreeCubesResearch.ID
open Finset Filter ArithmeticFunction

def weight (p : ℕ) : ℝ := if p%3=2 then Real.log p / p else 0

theorem weight_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ weight p := by
  have hl : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  unfold weight
  split <;> positivity

theorem large_mass (C : ℝ) : ∃ B : ℕ, C < ∑ p ∈ Nat.primesLE B, weight p := by
  by_contra! bound
  apply vonMangoldt.not_summable_residueClass_prime_div (a:=(2:ZMod 3)) (by decide)
  refine summable_of_sum_le (c:=C) ?_ ?_
  · intro p
    change 0 ≤ (if p.Prime then vonMangoldt.residueClass (2:ZMod 3) p else 0)/(p:ℝ)
    split
    · exact div_nonneg (vonMangoldt.residueClass_nonneg _ _) (by positivity)
    · simp
  intro S
  let T := S.filter Nat.Prime
  have sub : T ⊆ Nat.primesLE (S.sup id) := by
    intro p hp
    obtain ⟨hs,hp⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨le_sup (f:=id) hs,hp⟩
  refine le_trans ?_ (bound (S.sup id))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=weight) sub
    (fun p hp _ => weight_nonneg p (Nat.mem_primesLE.mp hp).2))
  change (∑ p ∈ S, (if p.Prime then vonMangoldt.residueClass (2:ZMod 3) p else 0)/(p:ℝ)) ≤
    ∑ p ∈ S with p.Prime, weight p
  rw [sum_filter]
  apply sum_le_sum
  intro p _
  have eq : (p:ZMod 3)=2 ↔ p%3=2 := by
    rw [show (2:ZMod 3)=((2:ℕ):ZMod 3) by simp, ZMod.natCast_eq_natCast_iff]
    rfl
  by_cases hp : p.Prime
  · simp [hp,weight,vonMangoldt.residueClass,Set.indicator,eq,vonMangoldt_apply_prime hp,
      ite_div]
  simp [hp]

theorem with_margin (L : ℕ) (hL : 0 < L) :
    ∀ᶠ N : ℕ in atTop,
      3 * ((L*N).primeCounting:ℝ) * Real.log (↑((L*N)^3):ℝ) <
        N * ∑ p ∈ Nat.primesLE N, weight p := by
  obtain ⟨B,hB⟩ := large_mass (9*(Real.log 4+1)*L)
  have pi := (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num)).filter_mono
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨T,hT⟩ := eventually_atTop.1 pi
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop T,eventually_ge_atTop 2] with N hN hT' h2
  have hln : N ≤ L*N := Nat.le_mul_of_pos_left N hL
  have hn := hT _ (hT'.trans hln)
  change (⌊((L*N:ℕ):ℝ)⌋₊.primeCounting:ℝ)≤
    (Real.log 4+1)*(↑(L*N):ℝ)/Real.log ↑(L*N) at hn
  rw [Nat.floor_natCast] at hn
  have pos : 0<Real.log (↑(L*N):ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < L*N by omega))
  have hb := (le_div_iff₀ pos).mp hn
  have sub : Nat.primesLE B ⊆ Nat.primesLE N := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hN,(Nat.mem_primesLE.mp hp).2⟩
  have hB' := hB.trans_le (sum_le_sum_of_subset_of_nonneg (f:=weight) sub
    (fun p hp _ => weight_nonneg p (Nat.mem_primesLE.mp hp).2))
  have hw := mul_lt_mul_of_pos_left hB' (show 0 < (N:ℝ) by exact_mod_cast (show 0<N by omega))
  rw [Nat.cast_pow,Real.log_pow]
  rw [Nat.cast_mul] at hb ⊢
  norm_num
  linarith only [hb,hw]

end ThreeCubesResearch.ID
