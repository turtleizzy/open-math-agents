import Dec30CubeDetectKummer
import Dec30CubeDetectCorrection

/-! The exact logarithmic coefficient for detecting one noncube in a fixed progression. -/
namespace ThreeCubesResearch.CubeDetect

open NumberField Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section
open Ideal

variable {K : Type} [Field K] [NumberField K] {L p : ℕ} {m : ℤ}
open HBMTranslatedHeckeDegreeOneMertens HBMTranslatedHeckeMertens
  HBMTranslatedHeckeAbsolute HBMTranslatedIdealCounting HBMTranslatedHeckeEuler
  Filter Topology
open scoped nonZeroDivisors


theorem Chart.rate (c : Chart K L m) (u : 0< L) (i : 3 ∣ L) (n : m≠0) :
    Rate (Pass L m) (1/Module.finrank ℚ K) := by
  apply rate_count (mass_limit K) (by exact_mod_cast
    (Module.finrank_pos (R:=ℚ) (M:=K)).ne')
  filter_upwards [eventually_gt_atTop L,eventually_gt_atTop m.natAbs] with p a b
  rw [mass,c.fiber u i a b n,flag]
  split <;> simp

def Detect (L : ℕ) (m : ℤ) (p : ℕ) : Prop :=
   Nat.Prime p ∧ L ∣ p-1 ∧ ∀ y : ZMod p, y^3≠m

theorem progression (u : 0< L) (i : 3 ∣ L) (v : Noncube m) :
    Rate (Detect L m) (2/(3*(L.totient:ℝ))) := by
  let : NeZero L := ⟨u.ne'⟩
  obtain ⟨F,f,t,⟨x⟩,e⟩ := cyclo L
  obtain ⟨E,g,k,⟨y⟩,a⟩ := cubic L v
  have b := x.rate u i (by decide)
  have d := y.rate u i v.ne
  rw [e] at b
  rw [a,Nat.cast_mul,Nat.cast_ofNat] at d
  have h : 2/(3*(L.totient:ℝ))=1/L.totient-1/((L.totient:ℝ)*3) := by ring
  rw [h]
  apply b.sub d
  · exact fun p w => ⟨w.1,w.2.1,1,by simp⟩
  intro p
  simp only [Detect,Pass]
  constructor
  · rintro ⟨j,o,c⟩
    exact ⟨⟨j,o,1,by simp⟩,fun ⟨_,_,z,eq⟩ => c z eq⟩
  rintro ⟨⟨j,o,_⟩,w⟩
  exact ⟨j,o,fun z eq => w ⟨j,o,z,eq⟩⟩

#print axioms progression
end

end ThreeCubesResearch.CubeDetect
