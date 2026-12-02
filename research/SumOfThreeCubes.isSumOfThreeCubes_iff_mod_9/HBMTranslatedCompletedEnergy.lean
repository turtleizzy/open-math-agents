import HBMTranslatedSmallModuliEnergy
import HBMTranslatedAllHighDenominators
import HBMTranslatedLowDenominator

/-! The complete weighted rational-frequency energy on the right side
of HBM 2004 (5.3), split into small moduli and the full large-modulus
range, for coefficients in any translated integral cube. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedCompletedEnergy
open Finset HBMTranslatedFareyCluster HBMTranslatedIntegerCube HBMTranslatedFrequencyReduction
  HBMTranslatedHighDenominator HBMTranslatedPrimitiveTriples HBMTranslatedDyadicEnergies
  HBMTranslatedGridParseval HBMTranslatedRationalLargeSieve HBMTranslatedSmallCRT

def energy (c : ℕ) (T : Finset Row) (U : Finset Vec) (a : Vec→ℂ) : ℝ :=
  ∑ w ∈ T,(w.1.divisors.card:ℝ)/(w.1:ℝ)^2*‖∑ v ∈ U,a v*ip (frequency c w) v‖^2

def prefactor (c N B : ℕ) : ℝ := 5*c*(HBMTranslatedReducedWeight.harmonic (c*B)+1)/N

def largeBudget (u v S : ℕ) : ℝ := 128*(S:ℝ)^3/(Real.sqrt 2)^u+
  (tauMax (2^(v+1)):ℝ)*(288*(2:ℝ)^v*S^2+18432*((2:ℝ)^v)^3)

theorem high {S u v c N : ℕ} [NeZero S] (uv : u≤v) (cp : 0<c) (np : 0<N)
    (B : ℕ) (T : Finset Row) (valid : ∀ w∈T,N<w.1 ∧ w.1≤B ∧ ∀ i,w.2 i<c*w.1)
    (region : ∀ w∈T,2^u≤(reduce (frequency c w)).1 ∧ (reduce (frequency c w)).1<2^(v+1))
    (z : Vec) (U : Finset Vec) (box : ∀ w∈U,∀ i,z i≤w i ∧ w i<z i+S) (a : Vec→ℂ) :
    energy c T U a≤(prefactor c N B*(1+2*Real.pi)^6*∑ x ∈ U,‖a x‖^2)*largeBudget u v S := by
  have e := HBMTranslatedAllHighDenominators.high (S:=S) uv cp np B T valid region (extension z U a)
  simp_rw [←translated z U box a,extension_energy z U box a] at e
  exact e

theorem complete {S u v c N : ℕ} [NeZero S] (uv : u≤v) (cp : 0<c) (np : 0<N)
    (B : ℕ) (T : Finset Row) (valid : ∀ w∈T,N<w.1 ∧ w.1≤B ∧ ∀ i,w.2 i<c*w.1)
    (region : ∀ w∈T,(reduce (frequency c w)).1<2^(v+1))
    (z : Vec) (U : Finset Vec) (box : ∀ w∈U,∀ i,z i≤w i ∧ w i<z i+S) (a : Vec→ℂ)
    (A : ℝ) (bound : ∀ r : Row, 0<r.1 → r.1≤2^u → (∀ i,r.2 i<r.1) →
      ‖∑ t ∈ U,a t*ip r t‖≤A) :
    energy c T U a ≤prefactor c N B*(2^u:ℝ)^4*A^2+
      (prefactor c N B*(1+2*Real.pi)^6*∑ x ∈ U,‖a x‖^2)*largeBudget u v S := by
  classical
  let r (w : Row) := (reduce (frequency c w)).1
  let L := T.filter (fun w => r w<2^u)
  let H := T.filter (fun w => 2^u≤r w)
  have cover : L∪H=T := by
    ext w
    by_cases h : w∈T <;> simp [L,H,h];omega
  have dis : Disjoint L H := disjoint_left.2 fun w hl hh =>
    (Nat.not_lt_of_ge (mem_filter.1 hh).2) (mem_filter.1 hl).2
  have combined : energy c T U a=energy c L U a+energy c H U a := by
    unfold energy;conv_lhs => rw [←cover,sum_union dis]
  rw [combined]
  apply add_le_add
  · simpa only [energy,prefactor,Nat.cast_pow,Nat.cast_ofNat] using
      HBMTranslatedSmallModuliEnergy.small cp np B L (fun w hw => valid w (mem_filter.1 hw).1)
        (fun _ hw => (mem_filter.1 hw).2.le) U a A bound
  · exact high uv cp np B H (fun w hw => valid w (mem_filter.1 hw).1)
      (fun w hw => ⟨(mem_filter.1 hw).2,region w (mem_filter.1 hw).1⟩) z U box a

#print axioms complete
end ThreeCubesResearch.HBMTranslatedCompletedEnergy
