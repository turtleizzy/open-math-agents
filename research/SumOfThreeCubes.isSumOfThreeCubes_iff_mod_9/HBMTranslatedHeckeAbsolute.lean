import HBMTranslatedIdealHarmonic
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Absolute convergence in the open Euler-product half-plane. The
majorant sums over the complete monoid of nonzero integral ideals, with
no restriction to rational prime splitting type or class number one. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeAbsolute
open Finset NumberField HBMTranslatedIdealCounting
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

theorem summable_ideals {σ : ℝ} (hs : 1<σ) :
    Summable (fun I : NZ K => (norm K I:ℝ)^(-σ)) := by
  obtain ⟨C,cn,count⟩ := counting K
  let r := 2*(2:ℝ)^(-σ)
  have rn : 0≤r := by dsimp [r];positivity
  have rs : r<1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (by linarith : -σ< -1)
    rw [Real.rpow_neg_one] at h;dsimp [r];linarith
  apply summable_of_sum_le (c:=2*C*(1-r)⁻¹) (fun I => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  intro U
  let bin (I : NZ K) := Nat.log 2 (norm K I)
  let N := U.sup bin+1
  have into (I) (hi : I∈U) : bin I∈range N := mem_range.2 <| Nat.lt_succ_of_le (le_sup (f:=bin) hi)
  rw [←sum_fiberwise_of_maps_to into]
  have fiber (j : ℕ) : (∑ I∈U.filter (fun I => bin I=j),(norm K I:ℝ)^(-σ))≤2*C*r^j := by
    let T := U.filter fun I => bin I=j
    have sub : T⊆below K (2^(j+1)) := by
      intro I hi;apply (mem_below I).2;rw [←(mem_filter.1 hi).2]
      exact (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
    have ub : (T.card:ℝ)≤C*(2:ℝ)^(j+1) := (show (T.card:ℝ)≤(below K (2^(j+1))).card by exact_mod_cast card_le_card sub).trans (by simpa using count (2^(j+1)))
    calc
      (∑ I∈T,(norm K I:ℝ)^(-σ))≤∑ _I∈T,((2:ℝ)^j)^(-σ) := by
        apply sum_le_sum;intro I hi
        have lb : 2^j≤norm K I := by rw [←(mem_filter.1 hi).2];exact Nat.pow_log_le_self 2 (positive I).ne'
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast lb) (by linarith)
      _ ≤ C*(2:ℝ)^(j+1)*((2:ℝ)^j)^(-σ) := by simpa using mul_le_mul_of_nonneg_right ub (Real.rpow_nonneg (by positivity) (-σ))
      _ = 2*C*r^j := by
        rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm (j:ℝ) (-σ),Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
        simp only [r,mul_pow,pow_succ];ring
  calc
    _ ≤ ∑ j∈range N,2*C*r^j := sum_le_sum fun j _ => fiber j
    _ ≤ _ := by
      rw [←mul_sum,←tsum_geometric_of_lt_one rn rs]
      exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one rn rs).sum_le_tsum _ (fun j _ => pow_nonneg rn j)) (by positivity)

#print axioms summable_ideals
end ThreeCubesResearch.HBMTranslatedHeckeAbsolute
