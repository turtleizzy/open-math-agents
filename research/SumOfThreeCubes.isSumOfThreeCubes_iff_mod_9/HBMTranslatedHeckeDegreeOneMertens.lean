import HBMTranslatedHeckeMertens
import HBMTranslatedHeckeHigherDegrees

/-! The principal Hecke prime series restricted to rational-prime
norms retains the exact unit coefficient of its logarithm at one. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeDegreeOneMertens
open NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeAbsolute HBMTranslatedHeckeEuler
  HBMTranslatedHeckeMertens HBMTranslatedHeckeHigherDegrees Filter Topology
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

abbrev First (K : Type*) [Field K] [NumberField K] := {P : PrimeIdeals K // (norm K P.val).Prime}

def constant (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log (dedekindZeta_residue K) - ∑' P : PrimeIdeals K,remainder 1 P -
    ∑' P : Higher K,(norm K P.val.val:ℝ)⁻¹

theorem high_limit (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun x : ℝ => ∑' P : Higher K,power x P.val) (𝓝[>] 1)
      (𝓝 (∑' P : Higher K,(norm K P.val.val:ℝ)⁻¹)) := by
  apply tendsto_tsum_of_dominated_convergence (HBMTranslatedHeckeHigherDegrees.summable K)
  · intro P
    have n : 0<(norm K P.val.val:ℝ) := by exact_mod_cast positive P.val.val
    have c : Continuous (fun x : ℝ => power x P.val) := by unfold power;fun_prop (disch:=positivity)
    simpa only [power,Real.rpow_neg_one] using (c.continuousAt.continuousWithinAt (s:=Set.Ioi (1:ℝ)) (x:=1)).tendsto
  · filter_upwards [self_mem_nhdsWithin] with x hx P
    obtain ⟨nn,ub,_⟩ := control P.val (show 1<x from hx).le
    simpa [Real.norm_eq_abs,abs_of_nonneg nn] using ub

theorem asymptotic (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun x : ℝ => (∑' P : First K,power x P.val)+Real.log (x-1)) (𝓝[>] 1)
      (𝓝 (constant K)) := by
  have h := (HBMTranslatedHeckeMertens.asymptotic K).sub (high_limit K)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h1 : 1<x := hx
  have ab : Summable (power x : PrimeIdeals K→ℝ) :=
    (summable_ideals K h1).subtype (fun I : NZ K => I.val.IsMaximal)
  have split := ab.tsum_subtype_add_tsum_subtype_compl (s:={P : PrimeIdeals K | (norm K P.val).Prime})
  change (∑' P : First K,power x P.val)+(∑' P : Higher K,power x P.val)=(∑' P : PrimeIdeals K,power x P) at split
  linarith

#print axioms asymptotic
end ThreeCubesResearch.HBMTranslatedHeckeDegreeOneMertens
