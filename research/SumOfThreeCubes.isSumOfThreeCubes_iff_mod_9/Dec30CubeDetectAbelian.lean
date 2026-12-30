import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! A rational noncube remains a noncube in an abelian extension. -/
namespace ThreeCubesResearch.CubeDetect

open Polynomial
open scoped Classical

set_option maxHeartbeats 1600000

def Noncube (m : ℤ) : Prop := ∀ x : ℚ, x^3≠m

theorem Noncube.ne {m : ℤ} (v : Noncube m) : m≠0 := by
  rintro rfl
  exact v 0 (by simp)

theorem real_cube (a : ℝ) : ∃ x : ℝ, x^3=a := by
  let u := |a| +1
  have h : 1≤ u := by unfold u; exact le_add_of_nonneg_left (abs_nonneg _)
  have j : u≤ u^3 := le_self_pow₀ h (by decide)
  obtain ⟨x,_,w⟩ := intermediate_value_Icc (show -u ≤ u by linarith)
    (show ContinuousOn (fun t : ℝ => t^3) _ from (continuous_id.pow 3).continuousOn)
    (show a ∈ Set.Icc ((-u)^3) (u^3) by
      unfold u at *
      constructor <;> linarith [le_abs_self a,neg_le_abs a])
  exact ⟨x,w⟩

variable {K : Type*} [Field K] [CharZero K]

noncomputable def readCube {m : ℤ} (x : K) (h : x^3=m) :
    AdjoinRoot (X^3-C (m:ℚ)) →ₐ[ℚ] K :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ K) x (by
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_intCast,h,sub_self])

theorem root_power {F : Type*} [Field F] (m : ℤ) :
    (AdjoinRoot.root (X^3-C (m:F)))^3=(m:AdjoinRoot (X^3-C (m:F))) := by
  let f := X^3-C (m:F)
  have w : aeval (AdjoinRoot.root f) f=0 :=
    (AdjoinRoot.aeval_eq f).trans (AdjoinRoot.mk_eq_zero.mpr (dvd_refl _))
  simpa [f,sub_eq_zero] using w

theorem Noncube.abelian {m : ℤ} (v : Noncube m) [IsAbelianGalois ℚ K] (x : K) :
    x^3≠m := by
  intro h
  let f := X^3-C (m:ℚ)
  let : Fact (Irreducible f) := ⟨X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3) v⟩
  let E := AdjoinRoot f
  let : FiniteDimensional ℚ E := (AdjoinRoot.powerBasis (Fact.out (p:=Irreducible f)).ne_zero).finite
  let : IsAbelianGalois ℚ E := IsAbelianGalois.of_algHom (readCube x h)
  obtain ⟨y,g⟩ := real_cube (m:ℝ)
  let i : E →ₐ[ℚ] ℝ := readCube y g
  let u : E := AdjoinRoot.root f
  have a : u^3=m := root_power m
  have w (σ : E ≃ₐ[ℚ] E) : σ u=u := by
    apply i.injective
    apply (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective
    have t : (σ u)^3=(m:E) := by rw [←map_pow,a];exact map_intCast σ m
    change (i (σ u))^3=(i u)^3
    rw [←map_pow i,←map_pow i,t,a]
  obtain ⟨z,e⟩ := (IsGalois.mem_range_algebraMap_iff_fixed u).mpr w
  apply v z
  apply (algebraMap ℚ E).injective
  rw [map_pow,e,a,map_intCast]

#print axioms Noncube.abelian

end ThreeCubesResearch.CubeDetect
