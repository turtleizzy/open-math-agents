import HBMTranslatedHeckePrimePowers
import HBMTranslatedHeckeEuler

/-! The prime ideals with composite rational norm contribute a
summable reciprocal-norm series in every number field. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeHigherDegrees
open Finset NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeEuler
  HBMTranslatedHeckePrimePowers Filter Topology
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

abbrev Higher (K : Type*) [Field K] [NumberField K] := {P : PrimeIdeals K // ¬(norm K P.val).Prime}

theorem count (U : Finset (Higher K)) (X : ℕ) (bound : ∀ P∈U,norm K P.val.val≤X) :
    U.card≤X.sqrt*Module.finrank ℚ K := by
  let pt (P : Higher K) : Ideal (𝓞 K)×ℕ := (P.val.val.val,1)
  have h := base_count (K:=K) (X:=X) (U.image pt) (by
    rintro _ hh;obtain ⟨P,hp,rfl⟩ := mem_image.1 hh
    exact ⟨P.val.property,Nat.zero_lt_one,by simpa [pt,HBMTranslatedIdealCounting.norm] using bound P hp,by simpa [pt,HBMTranslatedIdealCounting.norm] using P.property⟩)
  rw [image_image] at h
  have inj : Function.Injective (Prod.fst ∘ pt) :=
    fun _ _ eq => Subtype.ext (Subtype.ext (Subtype.ext eq))
  rwa [card_image_of_injective _ inj] at h

theorem summable (K : Type*) [Field K] [NumberField K] :
    Summable (fun P : Higher K => (norm K P.val.val:ℝ)⁻¹) := by
  let d : ℝ := Module.finrank ℚ K
  have dn : 0≤d := Nat.cast_nonneg _
  apply summable_of_sum_le (c:=4*d) (fun P => inv_nonneg.2 (Nat.cast_nonneg _))
  intro U
  let j (P : Higher K) := Nat.log 4 (norm K P.val.val)
  let N := U.sup j+1
  have into (P) (hp : P∈U) : j P∈range N := mem_range.2 <| Nat.lt_succ_of_le (le_sup (f:=j) hp)
  rw [←sum_fiberwise_of_maps_to into]
  have fiber (k : ℕ) :
      (∑ P∈U.filter (fun P => j P=k),(norm K P.val.val:ℝ)⁻¹)≤2*d*(1/2:ℝ)^k := by
    let T := U.filter fun P => j P=k
    have card := count T (4^(k+1)) (by
      intro P hp;rw [←(mem_filter.1 hp).2];exact (Nat.lt_pow_succ_log_self (by decide : 1<4) _).le)
    rw [show 4^(k+1)=(2^(k+1))^2 by rw [←pow_mul,show (k+1)*2=2*(k+1) by omega,pow_mul];norm_num,
      Nat.sqrt_eq'] at card
    have cc : (T.card:ℝ)≤(2:ℝ)^(k+1)*d := by dsimp [d];exact_mod_cast card
    calc
      (∑ P∈T,(norm K P.val.val:ℝ)⁻¹) ≤ ∑ _P∈T,((4:ℝ)^k)⁻¹ := by
        apply sum_le_sum;intro P hp
        have lb : 4^k≤norm K P.val.val := by
          rw [←(mem_filter.1 hp).2];exact Nat.pow_log_le_self 4 (positive P.val.val).ne'
        apply inv_anti₀ (by positivity)
        exact_mod_cast lb
      _ ≤ (2:ℝ)^(k+1)*d*((4:ℝ)^k)⁻¹ := by
        simpa using mul_le_mul_of_nonneg_right cc (inv_nonneg.2 (pow_nonneg (by norm_num : (0:ℝ)≤4) k))
      _ = 2*d*(1/2:ℝ)^k := by
        rw [show (4:ℝ)=2*2 by norm_num,mul_pow,pow_succ,one_div,inv_pow]
        field_simp
  calc
    _ ≤ ∑ k∈range N,2*d*(1/2:ℝ)^k := sum_le_sum (fun k _ => fiber k)
    _ ≤ 2*d*∑' k,(1/2:ℝ)^k := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _ (fun k _ => by positivity)) (by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)];ring

#print axioms summable
end ThreeCubesResearch.HBMTranslatedHeckeHigherDegrees
