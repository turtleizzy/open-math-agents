import HBMTranslatedHeckeEuler
import Mathlib.RingTheory.Multiplicity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Finite Euler products inject into the entire ideal sum by unique
factorization. The bound has a simple-pole upper majorant near 1
instead of a power depending on the field degree. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeSmoothIdeals
open Finset NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeEuler HBMTranslatedHeckeAbsolute
  Filter Topology
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

theorem element_prime (P : PrimeIdeals K) : Prime P.val.val :=
  Ideal.prime_of_isPrime (nonZeroDivisors.coe_ne_zero P.val) P.property.isPrime

def smooth {ι : Type*} [Fintype ι] (p : ι→PrimeIdeals K) (e : ι→ℕ) : NZ K := ∏ i,(p i).val^(e i)

theorem smooth_inj {ι : Type*} [Fintype ι] (p : ι→PrimeIdeals K) (inj : Function.Injective p) :
    Function.Injective (smooth p) := by
  have mult (j : ι) (e : ι→ℕ) : emultiplicity (p j).val.val (smooth p e).val=(e j:ℕ∞) := by
    rw [smooth,Submonoid.coe_finsetProd,Finset.emultiplicity_prod (element_prime _)]
    rw [sum_eq_single j]
    · rw [SubmonoidClass.coe_pow,emultiplicity_pow_self_of_prime (element_prime _)]
    · intro i _ ne
      rw [SubmonoidClass.coe_pow,emultiplicity_pow (element_prime _),
        emultiplicity_eq_zero_of_irreducible_ne (element_prime _).irreducible (element_prime _).irreducible
          (fun h => ne.symm (inj (Subtype.ext (Subtype.ext h)))),mul_zero]
    · simp
  intro a b eq;funext j
  have he := congrArg (fun I : NZ K => emultiplicity (p j).val.val I.val) eq
  simpa only [mult,ENat.natCast_inj] using he

theorem smooth_term {ι : Type*} [Fintype ι] (p : ι→PrimeIdeals K) (e : ι→ℕ) (σ : ℝ) :
    (norm K (smooth p e):ℝ)^(-σ)=∏ i,((norm K (p i).val:ℝ)^(-σ))^(e i) := by
  simp only [smooth,HBMTranslatedIdealCounting.norm,Submonoid.coe_finsetProd,SubmonoidClass.coe_pow,map_prod,map_pow,Nat.cast_prod,Nat.cast_pow]
  rw [←Real.finsetProd_rpow _ _ (fun i _ => pow_nonneg (Nat.cast_nonneg _) _)]
  apply prod_congr rfl;intro i _
  rw [←Real.rpow_natCast_mul (Nat.cast_nonneg _),mul_comm (e i:ℝ) (-σ),Real.rpow_mul_natCast (Nat.cast_nonneg _)]

theorem finite_product {ι : Type*} [Fintype ι] (p : ι→PrimeIdeals K) (inj : Function.Injective p)
    {σ : ℝ} (hs : 1<σ) :
    (∏ i,(1-(norm K (p i).val:ℝ)^(-σ))⁻¹)≤∑' I : NZ K,(norm K I:ℝ)^(-σ) := by
  let r (i : ι) := (norm K (p i).val:ℝ)^(-σ)
  have rn (i) : 0≤r i := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have small (i) : r i<1 := by
    change (norm K (p i).val:ℝ)^(-σ)<1
    rw [←Real.rpow_zero (norm K (p i).val:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast norm_gt_one (p i)) (by linarith)
  have conv := tendsto_finsetProd (s:=univ) (fun i _ => (hasSum_geometric_of_lt_one (rn i) (small i)).tendsto_sum_nat)
  apply le_of_tendsto' conv
  intro m
  rw [prod_univ_sum]
  let V := Fintype.piFinset (fun _ : ι => range m)
  have proj : ∀ e : ι→ℕ,(∏ i,(r i)^(e i))=(norm K (smooth p e):ℝ)^(-σ) := fun e => (smooth_term p e σ).symm
  simp_rw [proj]
  rw [←sum_image (f:=fun I : NZ K => (norm K I:ℝ)^(-σ)) (s:=V) (smooth_inj p inj).injOn]
  exact (summable_ideals K hs).sum_le_tsum _ fun I _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

#print axioms smooth_inj
#print axioms finite_product
end ThreeCubesResearch.HBMTranslatedHeckeSmoothIdeals
