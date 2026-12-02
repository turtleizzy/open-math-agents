import HBMTranslatedHeckeRadialSaving
import HBMTranslatedHeckeOrbitUnfold

/-! The unfolded smooth radial sum over actual integral ideals has finite
support at every real scale. There is no truncation remainder from units. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRadialUnfold
open NumberField NumberField.Units HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass HBMTranslatedHeckeOrbitUnfold
  HBMTranslatedHeckeRadialNorm HBMTranslatedHeckeUnitWindow Finset
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K] (J : NZ K)

def weights (Y : ℝ) (a : NZ K→ℂ) (I : ClassIdeals K J) : ℂ := a I.val * radial (J:=J) Y I.val

def cutoff (Y : ℝ) : ℕ := ⌈Real.exp ((Module.finrank ℚ K:ℝ)*(1+Real.log Y))⌉₊

theorem limited (Y : ℝ) (I : NZ K) (nz : radial (J:=J) Y I≠0) : norm K I≤cutoff (K:=K) Y := by
  have hn : |Real.log ((norm K J:ℝ)*norm K I)*(Module.finrank ℚ K:ℝ)⁻¹-Real.log Y|≤1 := by
    by_contra! h
    apply nz
    change max 0 (1-_) = 0
    exact max_eq_left (by linarith)
  have dp : (0:ℝ)<Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have jp : (1:ℝ)≤norm K J := by exact_mod_cast positive J
  have ip : (0:ℝ)<norm K I := by exact_mod_cast positive I
  have v := (abs_le.1 hn).2
  rw [←div_eq_mul_inv] at v
  have l : Real.log ((norm K J:ℝ)*norm K I)≤(1+Real.log Y)*(Module.finrank ℚ K:ℝ) :=
    (div_le_iff₀ dp).1 (by linarith)
  rw [←Real.exp_le_exp,Real.exp_log (mul_pos (zero_lt_one.trans_le jp) ip),mul_comm (1+Real.log Y)] at l
  have k : (norm K I:ℝ)≤Real.exp ((Module.finrank ℚ K:ℝ)*(1+Real.log Y)) := by nlinarith
  exact_mod_cast k.trans (Nat.le_ceil _)

def ideals (Y : ℝ) : Finset (ClassIdeals K J) := (below K (cutoff (K:=K) Y)).subtype _

theorem restrict (Y : ℝ) (a : NZ K→ℂ) :
    (∑' I : ClassIdeals K J,weights J Y a I)=∑ I∈ideals J Y,weights J Y a I := by
  apply tsum_eq_sum
  intro I off
  have bad : ¬norm K I.val≤cutoff (K:=K) Y := by simpa [ideals] using off
  have z : radial (J:=J) Y I.val=0 := by by_contra nz;exact bad (limited J Y _ nz)
  simp [weights,z]

theorem original (Y : ℝ) (a : NZ K→ℂ) :
    (∑' x : Nonzero J,weights J Y a (target J x)*(mass J x:ℂ)) =
      (∑' I : ClassIdeals K J,weights J Y a I)*(torsionOrder K:ℂ) := by
  rw [restrict]
  apply Eq.trans _ (unfold_sum J (ideals J Y) (weights J Y a))
  apply tsum_congr;intro x
  by_cases h : target J x∈ideals J Y
  · rw [if_pos h]
  · rw [if_neg h]
    have bad : ¬norm K (target J x).val≤cutoff (K:=K) Y := by simpa [ideals] using h
    have z : radial (J:=J) Y (target J x).val=0 := by by_contra nz;exact bad (limited J Y _ nz)
    simp [weights,z]

#print axioms original
end ThreeCubesResearch.HBMTranslatedHeckeRadialUnfold
