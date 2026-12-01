/-
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in MATHLIB-LICENSE.
Authors: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao,
  Ruben Van de Velde, Arend Mellendijk, Alastair Irving
Pinned-toolchain adaptation of mathlib commit cdb08df4ae069b7f33b0993a5042c7fb4d32b502.
-/

import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP

import WienerIkehara
import APCountLower

/-! Arithmetic-progression prime counts. The von Mangoldt limit is due to the
PrimeNumberTheoremAnd contributors listed above. The final inequality deducts
prime powers and the fixed initial segment using the pinned Chebyshev bounds. -/


open Nat hiding log
open ArithmeticFunction.vonMangoldt Filter LSeries Chebyshev Real Finset ZMod Asymptotics
open scoped Topology

private lemma sum_range_vonMangoldt_le (N : ℕ) : ∑ i ∈ range N, ArithmeticFunction.vonMangoldt i ≤ (log 4 + 4) * N := by
  calc
    _ ≤ ∑ n∈Icc 0 N,ArithmeticFunction.vonMangoldt n := sum_le_sum_of_subset_of_nonneg
      (fun n hn => mem_Icc.2 ⟨by omega,by have := mem_range.1 hn;omega⟩)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ψ N := by rw [psi_eq_sum_Icc,Nat.floor_natCast]
    _ ≤ _ := psi_le_const_mul_self (by positivity)

/-- **The prime number theorem in arithmetic progressions**, von Mangoldt form, stated for a unit
`a` of `ZMod q`: the average of `residueClass a` over `[0, x]` tends to `(φ q)⁻¹`. -/
theorem ArithmeticFunction.vonMangoldt.tendsto_sum_residueClass_div_atTop {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊, residueClass a n) / x) atTop (𝓝 (φ q)⁻¹) :=
  WienerIkehara.tendsto_sum_div (C := log 4 + 4) (G := LFunctionResidueClassAux a)
    { nonneg := residueClass_nonneg a
      sum_range_le N :=
        (sum_le_sum fun i _ ↦ residueClass_le a i).trans (sum_range_vonMangoldt_le N)
      continuousOn := continuousOn_LFunctionResidueClassAux a
      eqOn s hs := by rw [eqOn_LFunctionResidueClassAux ha hs]; push_cast; ring }

/-- **The prime number theorem in arithmetic progressions**, von Mangoldt form.  For `a` coprime
to `q`, the von Mangoldt function summed over `n ≤ x` with `n ≡ a [MOD q]` grows like
`x / φ q`. -/
theorem ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n) / x) atTop (𝓝 (φ q)⁻¹) := by
  apply (tendsto_sum_residueClass_div_atTop ((isUnit_iff_coprime a q).mpr ha)).congr
  simp [residueClass, Set.indicator_apply, sum_filter, natCast_eq_natCast_iff]

namespace A399669

/-- A lower bound with a fixed positive leading coefficient,
for any fixed reduced residue class and fixed lower prime cutoff. -/
theorem primes_through_progression_lower (m a B : ℕ) (hm : 0 < m) (ha : a.Coprime m) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c*X/Real.log X ≤ (primes_through m a B X).card := by
  let : NeZero m := ⟨hm.ne'⟩
  have hd : 0 < (m.totient:ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Nat.totient_pos.2 hm)
  refine ⟨(m.totient:ℝ)⁻¹/2,by positivity,primes_through_lower_of_psi m a B _ hd ?_⟩
  apply ((tendsto_sum_modEq_div_atTop ha).comp tendsto_natCast_atTop_atTop).congr
  intro X
  change (∑ n∈(Finset.Icc 0 ⌊(X:ℝ)⌋₊).filter (fun n => n ≡ a [MOD m]),ArithmeticFunction.vonMangoldt n)/X=_
  rw [Nat.floor_natCast,sum_filter,sum_filter,←add_sum_Ioc_eq_sum_Icc (Nat.zero_le X)]
  simp

end A399669
#print axioms A399669.primes_through_progression_lower
