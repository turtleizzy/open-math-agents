import Dec30CubeDetectAbelian
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Two integral generators describing the cyclotomic and pure cubic extensions. -/
namespace ThreeCubesResearch.CubeDetect

open NumberField Finset
open scoped Classical

set_option maxHeartbeats 1600000

open Polynomial

structure Chart (K : Type) [Field K] [NumberField K] (L : ℕ) (m : ℤ) where
  a : 𝓞 K
  b : 𝓞 K
  ar : IsPrimitiveRoot a L
  br : b^3=(m:𝓞 K)
  ext : ∀ f g : K →ₐ[ℚ] ℂ, f a=g a → f b=g b → f=g

variable {K : Type} [Field K] [NumberField K] {L : ℕ} [NeZero L] {m : ℤ}

theorem chart_of {a b : K} (ar : IsPrimitiveRoot a L) (br : b^3=(m:K))
    (g : ∀ f h : K →ₐ[ℚ] ℂ, f a=h a → f b=h b → f=h) : Nonempty (Chart K L m) := by
  have bi : IsIntegral ℤ b := IsIntegral.of_pow (by decide : 0<3)
    (br.symm ▸ (show IsIntegral ℤ (m:K) by simpa using (isIntegral_algebraMap (R:=ℤ) (A:=K) (x:=m))))
  let x : 𝓞 K := ⟨a,ar.isIntegral (NeZero.pos L)⟩
  let y : 𝓞 K := ⟨b,bi⟩
  have i : Function.Injective (algebraMap (𝓞 K) K) := RingOfIntegers.coe_injective
  refine ⟨⟨x,y,IsPrimitiveRoot.of_map_of_injective (show IsPrimitiveRoot
    (algebraMap (𝓞 K) K x) L from ar) i,?_,g⟩⟩
  apply i
  rw [map_pow,map_intCast]
  exact br

theorem cyclo (L : ℕ) [NeZero L] :
    ∃ (K : Type) (_f : Field K) (_k : @NumberField K _f),
      Nonempty (Chart K L 1) ∧ Module.finrank ℚ K=L.totient := by
  let F := CyclotomicField L ℚ
  let : IsCyclotomicExtension {L} ℚ F := CyclotomicField.isCyclotomicExtension L ℚ
  have h := IsCyclotomicExtension.zeta_spec L ℚ F
  refine ⟨F,inferInstance,inferInstance,chart_of h (b:=1) (by simp) ?_,
    IsCyclotomicExtension.Rat.finrank L F⟩
  intro f g e _
  apply (h.powerBasis ℚ).algHom_ext
  rw [h.powerBasis_gen ℚ];exact e

#print axioms cyclo

end ThreeCubesResearch.CubeDetect
