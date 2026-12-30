import Dec30CubeDetectChart

/-! Adjoining one cubic radical to a cyclotomic field gives a field of degree three times the totient. -/
namespace ThreeCubesResearch.CubeDetect

open NumberField Finset
open scoped Classical

set_option maxHeartbeats 1600000

open Polynomial

variable {m : ℤ}

theorem cubic (L : ℕ) [NeZero L] (v : Noncube m) :
    ∃ (K : Type) (_f : Field K) (_k : @NumberField K _f),
      Nonempty (Chart K L m) ∧ Module.finrank ℚ K=L.totient*3 := by
  let F := CyclotomicField L ℚ
  let : IsCyclotomicExtension {L} ℚ F := CyclotomicField.isCyclotomicExtension L ℚ
  let : IsAbelianGalois ℚ F := IsCyclotomicExtension.isAbelianGalois {L} ℚ F
  have h := IsCyclotomicExtension.zeta_spec L ℚ F
  let f := X^3-C (m:F)
  have ir : Irreducible f := X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3) v.abelian
  let : Fact (Irreducible f) := ⟨ir⟩
  let K := AdjoinRoot f
  let : FiniteDimensional F K := (AdjoinRoot.powerBasis ir.ne_zero).finite
  let : NumberField K := NumberField.of_module_finite F K
  have r := h.map_of_injective (AdjoinRoot.ofAlgHom ℚ f).injective
  refine ⟨K,inferInstance,inferInstance,chart_of r (root_power (F:=F) m) ?_,?_⟩
  · intro i j e t
    apply AdjoinRoot.algHom_ext' _ t
    apply (h.powerBasis ℚ).algHom_ext
    rw [h.powerBasis_gen ℚ];exact e
  rw [←Module.finrank_mul_finrank ℚ F K,IsCyclotomicExtension.Rat.finrank L F,
    (AdjoinRoot.powerBasis ir.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  simp [f]

#print axioms cubic

end ThreeCubesResearch.CubeDetect
