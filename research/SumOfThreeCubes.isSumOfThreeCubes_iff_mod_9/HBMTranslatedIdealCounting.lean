import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.Tactic

/-! Uniform upper bounds for finite families of nonzero integral ideals,
deduced from Mathlib's ideal-count asymptotic in every number field. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedIdealCounting
open Filter Topology NumberField Finset NumberField.InfinitePlace NumberField.Units
open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]
abbrev NZ (K : Type*) [Field K] [NumberField K] := (Ideal (𝓞 K))⁰

def norm (I : NZ K) := Ideal.absNorm (I : Ideal (𝓞 K))
variable {K}

theorem positive (I : NZ K) : 0<norm K I := by
  rw [norm,Nat.pos_iff_ne_zero,Ne,Ideal.absNorm_eq_zero_iff]
  exact nonZeroDivisors.coe_ne_zero I

def below (K : Type*) [Field K] [NumberField K] (n : ℕ) : Finset (NZ K) :=
  (Ideal.finite_setOfPred_absNorm_le₀ (S:=𝓞 K) n).toFinset

@[simp] theorem mem_below {n : ℕ} (I : NZ K) : I∈below K n ↔ norm K I≤n :=
  Set.Finite.mem_toFinset _

theorem counting (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ,0≤C ∧ ∀ n : ℕ,(below K n).card≤C*n := by
  let R : ℝ := (2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K * classNumber K) /
      (torsionOrder K * Real.sqrt |NumberField.discr K|)
  have lim : Tendsto (fun n : ℕ => ((below K n).card:ℝ)/n) atTop (𝓝 R) := by
    apply ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
    intro n
    dsimp only [Function.comp_apply]
    simp only [Nat.cast_le]
    unfold below
    rw [←Set.ncard_eq_toFinset_card _ (Ideal.finite_setOfPred_absNorm_le₀ (S:=𝓞 K) n)]
    rfl
  obtain ⟨M,hM⟩ := eventually_atTop.1 (lim.eventually_le_const (show R<R+1 by linarith))
  let C := max (R+1) ((below K M).card:ℝ)
  refine ⟨C,(Nat.cast_nonneg _).trans (le_max_right _ _),?_⟩
  intro n
  by_cases z : n=0
  · subst n
    have empty : below K 0=∅ := eq_empty_iff_forall_notMem.2 fun I h =>
      (Nat.not_le_of_gt (positive I)) ((mem_below I).1 h)
    simp [empty]
  have nr : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero z
  by_cases hi : M≤n
  · apply (div_le_iff₀ nr).1
    exact (hM n hi).trans (le_max_left ..)
  · have incl : below K n⊆below K M := fun I hi' => (mem_below I).2 ((mem_below I).1 hi' |>.trans (by omega))
    have hc : 0≤C := (Nat.cast_nonneg _).trans (le_max_right ..)
    calc
      _ ≤ ((below K M).card:ℝ) := by exact_mod_cast card_le_card incl
      _ ≤ C := le_max_right _ _
      _ = C*1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pos_of_ne_zero z : (1:ℝ)≤n) hc

#print axioms counting
end ThreeCubesResearch.HBMTranslatedIdealCounting
